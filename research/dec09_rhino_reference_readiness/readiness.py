"""Audit only the public VISTA lab metadata. Never load RF samples."""
import hashlib, json
from pathlib import Path
import numpy as np
import h5py

C=299_792_458
B=160_000_000
T_RES_NS=1e9/B
POSE_SHA={
 "tx":"8e4f07126ee6ddd02e89757bc9c02de0a151b0f257cc125b74fe050ac4803061",
 "rx":"a18e91b6db23d039c1bc9809fdb47f39f3558e8cd9913744ba3b019a12050545",
 "sphere1":"35fc92418282edcd9d73f3171cbfb5b3ca66c34ae0ad1b98004721c912d7f33b",
 "sphere2":"449507f01edc2cbe53f60f0d4ce856ec19e507324e60ad25d81cba5dda4babe8",
}
SOURCES={
 "doi":"https://doi.org/10.71758/refodat.72",
 "data_dict":"https://ems-tu-ilmenau.github.io/dataset/rhino/",
 "measurement_setup":"https://doi.org/10.1049/iet-map.2019.0991",
 "rights":"https://creativecommons.org/licenses/by/4.0/",
}

def safe_read(g,key,unit):
 d=g[key]
 assert d.attrs["BaseUnit"]==unit,(key,d.attrs["BaseUnit"],unit)
 k=float(d.attrs["UnitScaler"])
 assert k==1.0,(key,k)
 a=d[:]
 assert np.isfinite(a).all()
 return a

def read_pose(label, root):
 p=root/f"{label}.h5"
 h=hashlib.sha256(p.read_bytes()).hexdigest()
 assert h==POSE_SHA[label],(label,h)
 with h5py.File(p) as r:
  g=r["PoseData"]
  xyz=np.column_stack([safe_read(g,"Pos"+c,"m") for c in "XYZ"]).astype(np.float64)
  if label.startswith('sphere'):
   si=safe_read(g,"MetaData/Snapshot/Index","")
   ts=safe_read(g,"MetaData/Snapshot/TimeStamp","s")
   assert xyz.shape==(15_600,3)
   assert np.array_equal(si,np.arange(len(xyz)))
   assert np.max(np.abs(np.diff(ts)-64e-6))<1e-15
   assert 'Angle' not in g["MetaData"]
   return xyz,si,ts
  adeg=safe_read(g,"MetaData/Angle/BistaticAngle","deg")
  assert adeg.shape==(len(xyz),)
  return xyz,adeg

def safe6(x):
 return round(float(x),6)

def audit(root):
 tx,angles_tx=read_pose('tx',root)
 rx,angles_rx=read_pose('rx',root)
 s1,a1,t1=read_pose('sphere1',root)
 s2,a2,t2=read_pose('sphere2',root)
 assert tx.shape==(1,3) and np.array_equal(angles_tx,[0])
 assert rx.shape==(36,3) and np.array_equal(angles_rx,np.arange(0,360,10))
 assert np.array_equal(a1,a2) and np.array_equal(t1,t2)
 n=len(s1)
 centers=s1+s2
 grouped={}
 for r,adegree in zip(rx,angles_rx):
  delay0=np.linalg.norm(tx[0]-r)/C*1e9
  delay1=(np.linalg.norm(tx-s1,axis=1)+np.linalg.norm(r-s1,axis=1))/C*1e9
  delay2=(np.linalg.norm(tx-s2,axis=1)+np.linalg.norm(r-s2,axis=1))/C*1e9
  min_direct=np.minimum(delay1-delay0,delay2-delay0)
  sep_spheres=np.abs(delay2-delay1)
  sep_all=np.minimum(min_direct,sep_spheres)
  tol=5e-12
  assert np.min(min_direct)>=-tol # triangle inequality, evaluated only on audited geometry
  def counts(min_gap):
   return {f'{r}':int(np.sum(min_gap>=r*T_RES_NS)) for r in [1.0,1.5,2.0]}
  grouped[str(int(adegree))]={
   'role':'coverage_and_abstention_control_not_RF_scored' if adegree==180 else 'geometry_candidate_audit_only',
   'direct_candidate_delay_ns':safe6(delay0),
   'sphere1_geometric_delay_minmax_ns':[safe6(np.min(delay1)),safe6(np.max(delay1))],
   'sphere2_geometric_delay_minmax_ns':[safe6(np.min(delay2)),safe6(np.max(delay2))],
   'min_direct_to_either_sphere_max_ns':safe6(np.max(min_direct)),
   'min_pairwise_candidate_gap_max_ns':safe6(np.max(sep_all)),
   'max_direct_to_any_sphere_ns':safe6(np.max(np.maximum(delay1-delay0,delay2-delay0))),
   'max_sphere_to_sphere_ns':safe6(np.max(sep_spheres)),
   'snapshots_direct_clear_of_both_spheres_by_bandwidth_cells':counts(min_direct),
   'snapshots_all_three_pairwise_clear_by_bandwidth_cells':counts(sep_all),
  }
 return {'release':'BLOCKED_NO_ABSOLUTE_PATH_SCORE',
  'sources':SOURCES,
  'source_pose_sha256':POSE_SHA,
  'scope':'actual published mechanical pose arrays; nominal center-path geometry only; no held CIR/CFR decoded or scored',
  'bandwidth_hz':B,'nominal_inverse_bandwidth_ns':T_RES_NS,'speed_of_light_m_per_s':C,
  'independent_mechanical_encoder_documented':True,
  'receiver_angle_count':len(rx),
  'representative_trajectories_no_per_angle_axis':True,
  'sphere_pose_rows_each':n,'index_range_inclusive':[int(a1[0]),int(a1[-1])],
  'sphere_index_and_timestamp_axes_exactly_equal':True,
  'sphere_first_last_timestamp_s':[float(t1[0]),float(t1[-1])],
  'max_timestamp_difference_from_nominal_grid_s':float(np.max(np.abs(t1-a1*64e-6))),
  'sphere_shared_clock_axis_is_not_each_angle_capture_timestamp':True,
  'max_sphere_midpoint_offset_from_archive_origin_m':float(np.max(np.linalg.norm(centers/2,axis=1))),
  'unverified_requirements':['same_held_parent_per_run_mechanical_axis_and_phase_join',
      'independent_aperture_to_CFR_zero_delay_receipt_with_uncertainty'],
  'ready_for_described_RF_score':False,'by_angle_deg':grouped}
if __name__=='__main__':
 print(json.dumps(audit(Path('private')),sort_keys=True,indent=2,allow_nan=False))
