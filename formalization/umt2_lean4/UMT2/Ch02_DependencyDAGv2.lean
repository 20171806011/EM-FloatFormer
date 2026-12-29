/-
Copyright (c) 2026 UMT-2 Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-2 Formalization Contributors
-/
module

public import UMT2.Basic

/-!
# UMT-2 Verified Dependency DAG v2 (`UMT2/Ch02_DependencyDAGv2.lean`)

General finite directed-graph reachability and acyclicity kernel together with the
complete 729-node, 1,601-edge UMT-2 Dependency Atlas v2 instantiation.
-/

@[expose] public section

namespace UMT2
namespace Ch02

/-! ## Section 1: General Directed Graph Reachability & Acyclicity Kernel -/
section GraphKernel

/-- Finite directed graph represented as an edge list of `(source, target)` pairs. -/
abbrev DirectedGraph := List (Nat × Nat)

/-- Reflexive-transitive reachability along directed edges in `edges`. -/
inductive Reachable (edges : DirectedGraph) : Nat → Nat → Prop where
  | refl (u : Nat) : Reachable edges u u
  | step {u v w : Nat} : (u, v) ∈ edges → Reachable edges v w → Reachable edges u w

/-- Nonempty-path reachability (length `≥ 1`) along directed edges in `edges`. -/
inductive ReachablePlus (edges : DirectedGraph) : Nat → Nat → Prop where
  | single {u v : Nat} : (u, v) ∈ edges → ReachablePlus edges u v
  | cons {u v w : Nat} : (u, v) ∈ edges → ReachablePlus edges v w → ReachablePlus edges u w

/-- Every target in `targets` is reachable from `src` along `edges`. -/
def ReachableAll (edges : DirectedGraph) (src : Nat) (targets : List Nat) : Prop :=
  ∀ t ∈ targets, Reachable edges src t

/-- `target` is reachable from every node in `sources` along `edges`. -/
def AllReach (edges : DirectedGraph) (sources : List Nat) (target : Nat) : Prop :=
  ∀ s ∈ sources, Reachable edges s target

/-- `target` is not reachable from any node in `sources` along `edges`. -/
def NoneReaches (edges : DirectedGraph) (sources : List Nat) (target : Nat) : Prop :=
  ∀ s ∈ sources, ¬ Reachable edges s target

/-- Every nonempty path yields a reflexive-transitive reachability proof. -/
theorem ReachablePlus.toReachable {edges : DirectedGraph} {u v : Nat}
    (h : ReachablePlus edges u v) : Reachable edges u v := by
  induction h with
  | single he => exact Reachable.step he (Reachable.refl _)
  | cons he _ ih => exact Reachable.step he ih

/-- Transitivity of `Reachable`. -/
theorem Reachable.trans {edges : DirectedGraph} {u v w : Nat}
    (h1 : Reachable edges u v) (h2 : Reachable edges v w) : Reachable edges u w := by
  induction h1 with
  | refl _ => exact h2
  | step he _ ih => exact Reachable.step he (ih h2)

/-- A path is either trivial (`u = v`) or nonempty (`ReachablePlus`). -/
theorem reachable_iff_eq_or_reachablePlus {edges : DirectedGraph} {u v : Nat} :
    Reachable edges u v ↔ u = v ∨ ReachablePlus edges u v := by
  constructor
  · intro h
    induction h with
    | refl _ => exact Or.inl rfl
    | step he _ ih =>
      rcases ih with rfl | hplus
      · exact Or.inr (ReachablePlus.single he)
      · exact Or.inr (ReachablePlus.cons he hplus)
  · intro h
    rcases h with rfl | hplus
    · exact Reachable.refl _
    · exact hplus.toReachable

/-- Strict rank descent along every nonempty directed path. -/
theorem rank_lt_of_reachablePlus (edges : DirectedGraph) (rank : Nat → Nat)
    (hrank : ∀ e ∈ edges, rank e.2 < rank e.1) {u v : Nat}
    (h : ReachablePlus edges u v) : rank v < rank u := by
  induction h with
  | single he => exact hrank _ he
  | cons he _ ih => exact Nat.lt_trans ih (hrank _ he)

/-- Rank certificate implies complete acyclicity (zero directed cycles of length `≥ 1`). -/
theorem acyclic_of_rank_lt (edges : DirectedGraph) (rank : Nat → Nat)
    (hrank : ∀ e ∈ edges, rank e.2 < rank e.1) : ∀ u, ¬ ReachablePlus edges u u := by
  intro u hu
  exact Nat.lt_irrefl (rank u) (rank_lt_of_reachablePlus edges rank hrank hu)

/-- Rank separation rules out reachability between distinct nodes when `rank u ≤ rank v`. -/
theorem not_reachable_of_rank_le (edges : DirectedGraph) (rank : Nat → Nat)
    (hrank : ∀ e ∈ edges, rank e.2 < rank e.1) {u v : Nat}
    (hne : u ≠ v) (hle : rank u ≤ rank v) : ¬ Reachable edges u v := by
  intro hreach
  rcases reachable_iff_eq_or_reachablePlus.mp hreach with rfl | hplus
  · exact hne rfl
  · exact Nat.not_lt_of_ge hle (rank_lt_of_reachablePlus edges rank hrank hplus)

/-- Downward closure of a Boolean invariant along `Reachable`. -/
theorem closed_pred_of_reachable (edges : DirectedGraph) (P : Nat → Bool)
    (hclosed : ∀ e ∈ edges, P e.1 = true → P e.2 = true) {u v : Nat}
    (h : Reachable edges u v) (hu : P u = true) : P v = true := by
  induction h with
  | refl _ => exact hu
  | step he _ ih => exact ih (hclosed _ he hu)

/-- Downward-closed Boolean invariant certificate for non-reachability. -/
theorem not_reachable_of_closed_pred (edges : DirectedGraph) (P : Nat → Bool)
    (hclosed : ∀ e ∈ edges, P e.1 = true → P e.2 = true) {root target : Nat}
    (hroot : P root = true) (htarget : P target = false) :
    ¬ Reachable edges root target := by
  intro hreach
  have ht : P target = true := closed_pred_of_reachable edges P hclosed hreach hroot
  rw [htarget] at ht
  exact Bool.noConfusion ht

/-- Boolean edge membership check in `edges`. -/
def hasEdge (edges : DirectedGraph) (u v : Nat) : Bool :=
  edges.any (fun e => e.1 == u && e.2 == v)

private lemma exists_of_any {α : Type*} {p : α → Bool} {xs : List α}
    (h : xs.any p = true) : ∃ x ∈ xs, p x = true := by
  induction xs with
  | nil => cases h
  | cons a tl ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    rcases h with ha | htl
    · exact ⟨a, List.mem_cons.mpr (Or.inl rfl), ha⟩
    · obtain ⟨x, hx, hpx⟩ := ih htl
      exact ⟨x, List.mem_cons.mpr (Or.inr hx), hpx⟩

/-- Soundness of `hasEdge`: `hasEdge edges u v = true` implies `(u, v) ∈ edges`. -/
theorem mem_of_hasEdge {edges : DirectedGraph} {u v : Nat}
    (h : hasEdge edges u v = true) : (u, v) ∈ edges := by
  obtain ⟨e, he, hpred⟩ := exists_of_any h
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  have heq : e = (u, v) := Prod.ext hpred.1 hpred.2
  rwa [← heq]

/-- Explicit Boolean validator for a nonempty node sequence forming a directed path. -/
def validPath (edges : DirectedGraph) : List Nat → Bool
  | [] => false
  | [_] => true
  | u :: v :: rest => hasEdge edges u v && validPath edges (v :: rest)

/-- Witness path verification implies `Reachable edges u v`. -/
theorem reachable_of_path (edges : DirectedGraph) :
    ∀ (p : List Nat) (u v : Nat),
      p.head? = some u → p.getLast? = some v → validPath edges p = true →
      Reachable edges u v
  | [], _, _, hhead, _, _ => by cases hhead
  | [x], u, v, hhead, hlast, _ => by
    have h1 : x = u := Option.some.inj hhead
    have h2 : x = v := Option.some.inj hlast
    subst h1; subst h2; exact Reachable.refl _
  | x :: y :: rest, u, v, hhead, hlast, hvalid => by
    have h1 : x = u := Option.some.inj hhead; subst h1
    simp only [validPath, Bool.and_eq_true] at hvalid
    exact Reachable.step (mem_of_hasEdge hvalid.1)
      (reachable_of_path edges (y :: rest) y v rfl hlast hvalid.2)

private lemma mem_of_all {α : Type*} {p : α → Bool} {xs : List α}
    (h : xs.all p = true) : ∀ x ∈ xs, p x = true := by
  intro x hx
  induction xs with
  | nil => cases hx
  | cons a tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | htl
    · exact h.1
    · exact ih h.2 htl

private lemma all_append_of_all {α : Type*} {p : α → Bool} {xs ys : List α}
    (hx : xs.all p = true) (hy : ys.all p = true) : (xs ++ ys).all p = true := by
  induction xs with
  | nil => exact hy
  | cons a tl ih =>
    simp only [List.cons_append, List.all_cons, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

private lemma bool_imp_of_not_or {a b : Bool} (hor : (!a || b) = true) (ha : a = true) :
    b = true := by
  cases a <;> cases b <;>
    first | rfl | exact absurd ha (by decide) | exact absurd hor (by decide)

private lemma noneReaches_of_closed_pred (edges : DirectedGraph) (P : Nat → Bool)
    (hclosed : ∀ e ∈ edges, P e.1 = true → P e.2 = true)
    {sources : List Nat} {target : Nat}
    (hs : sources.all P = true) (ht : P target = false) :
    NoneReaches edges sources target := by
  intro s hmem
  exact not_reachable_of_closed_pred edges P hclosed (mem_of_all hs s hmem) ht

end GraphKernel

/-! ## Section 2: UMT-2 Dependency Atlas v2 Nodes (`729` Nodes) & Radix Dispatch -/
section AtlasNodesAndRadix

/-- Total number of nodes in UMT-2 Dependency Atlas v2. -/
abbrev umt2NodeCount : Nat := 729
/-- Total number of directed dependency edges in UMT-2 Dependency Atlas v2. -/
abbrev umt2EdgeCount : Nat := 1601

namespace NodeId
abbrev BASE : Nat := 0
abbrev TEST : Nat := 1
abbrev S : Nat := 2
abbrev HALT : Nat := 3
abbrev QE : Nat := 4
abbrev DGK : Nat := 5
abbrev ZUCK : Nat := 6
abbrev CHEN : Nat := 7
abbrev A1 : Nat := 8
abbrev A6 : Nat := 9
abbrev A8 : Nat := 10
abbrev AUX49 : Nat := 11
abbrev ADUAL : Nat := 12
abbrev ZIP : Nat := 13
abbrev BIB : Nat := 14
abbrev at_U01 : Nat := 16
abbrev at_U02 : Nat := 17
abbrev at_U03 : Nat := 18
abbrev at_U12 : Nat := 27
abbrev at_U18 : Nat := 33
abbrev at_U21 : Nat := 36
abbrev at_U22 : Nat := 37
abbrev at_U36 : Nat := 51
abbrev at_U38 : Nat := 53
abbrev at_E00 : Nat := 57
abbrev at_E01 : Nat := 58
abbrev at_E02 : Nat := 59
abbrev at_E03 : Nat := 60
abbrev at_E05 : Nat := 62
abbrev at_E22 : Nat := 79
abbrev GREEDY : Nat := 237
abbrev U01 : Nat := 238
abbrev U02 : Nat := 239
abbrev U03 : Nat := 240
abbrev E01 : Nat := 241
abbrev E02 : Nat := 242
abbrev E05 : Nat := 243
abbrev E08 : Nat := 244
abbrev E12 : Nat := 245
abbrev E25 : Nat := 246
abbrev M01 : Nat := 247
abbrev J02 : Nat := 248
abbrev J05 : Nat := 249
abbrev J39_bound : Nat := 250
abbrev J58 : Nat := 251
abbrev U16 : Nat := 253
abbrev U20_limit : Nat := 254
abbrev U04 : Nat := 256
abbrev E03 : Nat := 258
abbrev E29_zero : Nat := 259
abbrev E06 : Nat := 262
abbrev M02 : Nat := 267
abbrev J03 : Nat := 269
abbrev J55 : Nat := 270
abbrev J32_factor : Nat := 271
abbrev U41 : Nat := 275
abbrev U20_eff : Nat := 276
abbrev U05 : Nat := 278
abbrev E04 : Nat := 280
abbrev M03 : Nat := 283
abbrev M43 : Nat := 284
abbrev M08_causal : Nat := 285
abbrev J04 : Nat := 287
abbrev J21 : Nat := 288
abbrev J01 : Nat := 289
abbrev U20_tail : Nat := 292
abbrev U06 : Nat := 294
abbrev E07 : Nat := 296
abbrev E24 : Nat := 297
abbrev E04_group : Nat := 298
abbrev M04 : Nat := 300
abbrev M06 : Nat := 301
abbrev J06 : Nat := 302
abbrev J08 : Nat := 305
abbrev J10 : Nat := 306
abbrev J16 : Nat := 307
abbrev J18 : Nat := 308
abbrev J23 : Nat := 309
abbrev J26 : Nat := 310
abbrev U07 : Nat := 312
abbrev E09 : Nat := 313
abbrev E26 : Nat := 314
abbrev M16 : Nat := 316
abbrev M37 : Nat := 317
abbrev M05_calc : Nat := 318
abbrev M07 : Nat := 320
abbrev M12 : Nat := 321
abbrev J07 : Nat := 323
abbrev J09 : Nat := 324
abbrev J11_upper : Nat := 325
abbrev J17 : Nat := 327
abbrev J19 : Nat := 329
abbrev J18_pen : Nat := 330
abbrev J24 : Nat := 331
abbrev J27 : Nat := 332
abbrev U08 : Nat := 334
abbrev E10 : Nat := 336
abbrev E27 : Nat := 338
abbrev M17 : Nat := 340
abbrev M38_mix : Nat := 342
abbrev M39 : Nat := 343
abbrev M44 : Nat := 344
abbrev M08 : Nat := 346
abbrev M13 : Nat := 348
abbrev bang_J04 : Nat := 349
abbrev bang_J08 : Nat := 351
abbrev J09_slope : Nat := 353
abbrev J20 : Nat := 356
abbrev J25 : Nat := 358
abbrev bang_J26 : Nat := 359
abbrev U09 : Nat := 362
abbrev E11 : Nat := 364
abbrev bang_E24 : Nat := 365
abbrev M18 : Nat := 368
abbrev M38 : Nat := 369
abbrev M46 : Nat := 370
abbrev M11 : Nat := 371
abbrev bang_M43 : Nat := 373
abbrev M09 : Nat := 376
abbrev M14 : Nat := 378
abbrev J22 : Nat := 379
abbrev J29 : Nat := 380
abbrev J53 : Nat := 381
abbrev J11 : Nat := 382
abbrev J36 : Nat := 383
abbrev J11_pair : Nat := 384
abbrev bang_J23 : Nat := 386
abbrev U10 : Nat := 389
abbrev E13 : Nat := 391
abbrev M19 : Nat := 393
abbrev M47 : Nat := 396
abbrev M45 : Nat := 398
abbrev M48 : Nat := 399
abbrev M10 : Nat := 401
abbrev M15 : Nat := 403
abbrev M40 : Nat := 404
abbrev M87 : Nat := 405
abbrev J28 : Nat := 407
abbrev J30 : Nat := 408
abbrev J54 : Nat := 409
abbrev J12 : Nat := 412
abbrev J37 : Nat := 413
abbrev bang_U03 : Nat := 414
abbrev E14 : Nat := 417
abbrev M20 : Nat := 419
abbrev side_M_954 : Nat := 421
abbrev side_M_998 : Nat := 422
abbrev M73 : Nat := 424
abbrev M49 : Nat := 426
abbrev M41 : Nat := 428
abbrev M05 : Nat := 432
abbrev bang_J29 : Nat := 434
abbrev J13 : Nat := 438
abbrev J56 : Nat := 441
abbrev U11 : Nat := 442
abbrev U24 : Nat := 443
abbrev side_U_327 : Nat := 444
abbrev E15 : Nat := 446
abbrev M21 : Nat := 448
abbrev M50 : Nat := 451
abbrev M51 : Nat := 452
abbrev M52 : Nat := 453
abbrev M42 : Nat := 454
abbrev J31 : Nat := 456
abbrev J32 : Nat := 457
abbrev side_J_287 : Nat := 458
abbrev J14 : Nat := 460
abbrev U12 : Nat := 463
abbrev U25 : Nat := 464
abbrev E16 : Nat := 466
abbrev M22 : Nat := 467
abbrev bang_M41 : Nat := 471
abbrev J31_range : Nat := 474
abbrev J33 : Nat := 475
abbrev J15 : Nat := 477
abbrev U13 : Nat := 478
abbrev U26 : Nat := 480
abbrev E17 : Nat := 482
abbrev M23 : Nat := 484
abbrev side_M_1301 : Nat := 485
abbrev M53 : Nat := 486
abbrev side_J_938 : Nat := 487
abbrev J34 : Nat := 489
abbrev U14 : Nat := 492
abbrev U27 : Nat := 494
abbrev E18 : Nat := 496
abbrev M24 : Nat := 498
abbrev M54 : Nat := 499
abbrev M58 : Nat := 500
abbrev bang_J32 : Nat := 501
abbrev J35 : Nat := 503
abbrev J41 : Nat := 504
abbrev bang_U13 : Nat := 505
abbrev U28 : Nat := 508
abbrev E19 : Nat := 510
abbrev M25 : Nat := 512
abbrev M55 : Nat := 514
abbrev J38 : Nat := 516
abbrev J42 : Nat := 518
abbrev U15 : Nat := 519
abbrev U14_phi : Nat := 520
abbrev E20 : Nat := 523
abbrev E19_estimate : Nat := 524
abbrev bang_M21 : Nat := 525
abbrev M56 : Nat := 528
abbrev M59 : Nat := 529
abbrev M55_dual : Nat := 530
abbrev J39 : Nat := 531
abbrev J43 : Nat := 533
abbrev U17 : Nat := 535
abbrev bang_E07 : Nat := 536
abbrev M26 : Nat := 538
abbrev M32 : Nat := 539
abbrev M61 : Nat := 540
abbrev M63 : Nat := 541
abbrev M65 : Nat := 542
abbrev M57 : Nat := 544
abbrev J40 : Nat := 547
abbrev J44 : Nat := 548
abbrev E21 : Nat := 551
abbrev E30 : Nat := 552
abbrev M27 : Nat := 554
abbrev M33 : Nat := 555
abbrev M66 : Nat := 559
abbrev M75 : Nat := 560
abbrev M65_entropy : Nat := 561
abbrev M60 : Nat := 563
abbrev bang_J43 : Nat := 566
abbrev U21 : Nat := 568
abbrev U18_q : Nat := 569
abbrev E22 : Nat := 571
abbrev E31 : Nat := 573
abbrev M28 : Nat := 574
abbrev M34 : Nat := 576
abbrev M33_short : Nat := 577
abbrev M71 : Nat := 579
abbrev M76 : Nat := 580
abbrev bang_M53 : Nat := 581
abbrev M85 : Nat := 583
abbrev J45 : Nat := 584
abbrev J44_rate : Nat := 585
abbrev U22 : Nat := 586
abbrev U18 : Nat := 587
abbrev U30 : Nat := 588
abbrev side_E_582 : Nat := 589
abbrev U33 : Nat := 590
abbrev E23 : Nat := 592
abbrev M29 : Nat := 595
abbrev M30 : Nat := 596
abbrev bang_M32 : Nat := 597
abbrev M72 : Nat := 600
abbrev M83 : Nat := 601
abbrev M77 : Nat := 603
abbrev M78 : Nat := 604
abbrev M62 : Nat := 605
abbrev bang_J41 : Nat := 607
abbrev U19 : Nat := 611
abbrev U23 : Nat := 612
abbrev U34 : Nat := 615
abbrev U37 : Nat := 616
abbrev U33_gap : Nat := 617
abbrev side_M_1627 : Nat := 618
abbrev E28 : Nat := 620
abbrev M31 : Nat := 623
abbrev M82 : Nat := 624
abbrev M74 : Nat := 626
abbrev M79 : Nat := 629
abbrev J46 : Nat := 631
abbrev J47 : Nat := 632
abbrev side_M_222 : Nat := 633
abbrev side_M_575 : Nat := 634
abbrev side_M_1493 : Nat := 635
abbrev U20 : Nat := 637
abbrev U35 : Nat := 641
abbrev U38 : Nat := 642
abbrev U39 : Nat := 644
abbrev E29 : Nat := 646
abbrev E22_full : Nat := 647
abbrev bang_M27 : Nat := 648
abbrev M64 : Nat := 650
abbrev M31_squeeze : Nat := 651
abbrev bang_M75 : Nat := 654
abbrev bang_M78 : Nat := 655
abbrev J48 : Nat := 658
abbrev U29 : Nat := 660
abbrev side_U_513 : Nat := 661
abbrev U36 : Nat := 663
abbrev E32 : Nat := 667
abbrev M35 : Nat := 668
abbrev M67 : Nat := 669
abbrev side_M_1970 : Nat := 671
abbrev M80 : Nat := 672
abbrev M79_phi : Nat := 673
abbrev J49 : Nat := 675
abbrev bang_U24 : Nat := 676
abbrev U31 : Nat := 678
abbrev U32 : Nat := 679
abbrev side_U_1009 : Nat := 680
abbrev bang_U36 : Nat := 681
abbrev side_E_768 : Nat := 682
abbrev bang_M35 : Nat := 684
abbrev M36 : Nat := 685
abbrev M84 : Nat := 686
abbrev M68 : Nat := 687
abbrev bang_J47 : Nat := 689
abbrev side_U_737 : Nat := 691
abbrev U40 : Nat := 694
abbrev E00 : Nat := 695
abbrev M69 : Nat := 698
abbrev side_M_1909 : Nat := 699
abbrev J50 : Nat := 700
abbrev U00 : Nat := 701
abbrev bang_M67 : Nat := 704
abbrev bang_M68 : Nat := 705
abbrev J51 : Nat := 708
abbrev M70 : Nat := 710
abbrev side_J_1415 : Nat := 711
abbrev J52 : Nat := 712
abbrev M81 : Nat := 714
abbrev bang_J51 : Nat := 715
abbrev side_U_332 : Nat := 717
abbrev J57 : Nat := 719
abbrev side_M_1958 : Nat := 720
abbrev side_M_1967 : Nat := 721
abbrev J00 : Nat := 722
abbrev M86 : Nat := 724
abbrev M00 : Nat := 726
end NodeId

def dispatch8 {α : Type} (d x0 x1 x2 x3 x4 x5 x6 x7 : α) : Nat → α
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
  | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7 | _ => d

def dispatch12 {α : Type}
    (d x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) : Nat → α
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
  | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7
  | 8 => x8 | 9 => x9 | 10 => x10 | 11 => x11 | _ => d

private lemma dispatch12_of_ge {α : Type}
    (d x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) {n : Nat} (hn : 12 ≤ n) :
    dispatch12 d x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 n = d := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => exact absurd hn (by decide)
  | _ + 12 => rfl

/-- Packed `(rank * 1024 + mask)` table via 3-level radix dispatch. -/
def umt2Meta (u : Nat) : Nat :=
  dispatch12 511
    (dispatch8 511
      (dispatch8 511 511 511 510 511 495 507 503 509 (u % 8))
      (dispatch8 511 511 511 511 511 511 479 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      ((u % 64) / 8))
    (dispatch8 511
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      ((u % 64) / 8))
    (dispatch8 511
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      ((u % 64) / 8))
    (dispatch8 511
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 1535 1535 1534 (u % 8))
      (dispatch8 511 1535 1535 1534 1535 1535 1535 1535 1535 (u % 8))
      (dispatch8 511 2047 2047 2047 2015 2559 2559 2559 2558 (u % 8))
      ((u % 64) / 8))
    (dispatch8 511
      (dispatch8 511 2559 2559 2559 2559 2558 2559 2559 2559 (u % 8))
      (dispatch8 511 2559 2559 2559 2559 3071 3071 3071 3071 (u % 8))
      (dispatch8 511 3071 3039 3583 3583 3567 3583 3583 3583 (u % 8))
      (dispatch8 511 3583 3583 3583 3583 3583 3583 4095 4095 (u % 8))
      (dispatch8 511 4095 4095 4095 4607 4591 4607 4607 4607 (u % 8))
      (dispatch8 511 4607 4607 4607 4607 4607 4607 5119 5119 (u % 8))
      (dispatch8 511 5119 5119 5119 5119 5119 5119 5119 5631 (u % 8))
      (dispatch8 511 5631 5631 5631 5631 5631 5631 5631 5631 (u % 8))
      ((u % 64) / 8))
    (dispatch8 511
      (dispatch8 511 5631 5631 6143 6143 6143 6143 6143 6143 (u % 8))
      (dispatch8 511 6143 6143 6143 6143 6143 6655 6655 6655 (u % 8))
      (dispatch8 511 6655 6655 6655 6655 6655 6655 6655 6655 (u % 8))
      (dispatch8 511 6655 6655 6639 6655 6655 7167 7167 7167 (u % 8))
      (dispatch8 511 7167 7167 7167 7167 7167 7167 7167 7167 (u % 8))
      (dispatch8 511 7167 7679 7679 7679 7679 7679 7679 7679 (u % 8))
      (dispatch8 511 7679 7663 7679 7679 7679 7679 7679 7663 (u % 8))
      (dispatch8 511 7663 7679 7679 8191 8191 8191 8191 8191 (u % 8))
      ((u % 64) / 8))
    (dispatch8 511
      (dispatch8 511 8191 8191 8191 8191 8703 8703 8703 8703 (u % 8))
      (dispatch8 511 8703 8687 8687 8703 8687 8703 8703 8703 (u % 8))
      (dispatch8 511 8687 8687 8703 8699 8703 8655 9215 9215 (u % 8))
      (dispatch8 511 9215 9215 9215 9215 9215 9215 9727 9727 (u % 8))
      (dispatch8 511 9727 9727 9711 9711 9711 9727 9727 9727 (u % 8))
      (dispatch8 511 9727 9727 9727 9711 9711 9723 9727 9679 (u % 8))
      (dispatch8 511 9727 10239 10239 10239 10239 10239 10239 10239 (u % 8))
      (dispatch8 511 10239 10239 10751 10751 10750 10751 10751 10735 (u % 8))
      ((u % 64) / 8))
    (dispatch8 511
      (dispatch8 511 10735 10751 10751 10751 10751 10743 10735 10751 (u % 8))
      (dispatch8 511 11263 11263 10751 11263 11263 11263 11775 11775 (u % 8))
      (dispatch8 511 11775 11775 11775 11759 11775 11775 11767 11759 (u % 8))
      (dispatch8 511 11759 12287 12287 12287 12287 12287 12799 12799 (u % 8))
      (dispatch8 511 12799 12799 12799 12783 12783 12787 12783 12799 (u % 8))
      (dispatch8 511 13311 13311 13311 13311 13823 13823 13823 13823 (u % 8))
      (dispatch8 511 13823 13807 13807 13807 13807 14335 14335 14175 (u % 8))
      (dispatch8 511 14335 14847 14847 14847 14847 14847 14847 14831 (u % 8))
      ((u % 64) / 8))
    (dispatch8 511
      (dispatch8 511 14831 14831 14831 14831 15359 15199 15359 15871 (u % 8))
      (dispatch8 511 15871 15871 15871 15871 15871 15855 15855 15855 (u % 8))
      (dispatch8 511 15855 15855 15855 16383 16383 16383 16895 16895 (u % 8))
      (dispatch8 511 16895 16895 16879 16879 16879 16879 16879 16879 (u % 8))
      (dispatch8 511 16879 16879 17407 17407 17407 17919 17919 17918 (u % 8))
      (dispatch8 511 17919 17903 17903 17903 17903 17903 17903 17903 (u % 8))
      (dispatch8 511 17903 17903 17903 17903 18431 18431 18431 18431 (u % 8))
      (dispatch8 511 18943 18943 18942 18942 18943 18943 18927 18927 (u % 8))
      ((u % 64) / 8))
    (dispatch8 511
      (dispatch8 511 18927 18927 18927 18927 18927 18927 18927 18927 (u % 8))
      (dispatch8 511 19455 19455 19967 19902 19967 19950 19950 19966 (u % 8))
      (dispatch8 511 19966 19967 19951 19951 19951 19951 19951 19951 (u % 8))
      (dispatch8 511 19951 19950 19951 19951 19951 19951 19951 20479 (u % 8))
      (dispatch8 511 20479 20991 20926 20926 20926 20991 20974 20974 (u % 8))
      (dispatch8 511 20974 20974 20974 20990 20990 20975 20975 20975 (u % 8))
      (dispatch8 511 20974 20975 20975 20974 20975 20975 20975 21087 (u % 8))
      (dispatch8 511 21503 21950 21934 21934 21950 21934 21950 21950 (u % 8))
      ((u % 64) / 8))
    (dispatch8 511
      (dispatch8 511 21998 21998 21998 21998 21998 22014 22014 22014 (u % 8))
      (dispatch8 511 21999 21999 21999 21999 21998 21999 21999 21999 (u % 8))
      (dispatch8 511 21999 22111 22527 22958 22974 22974 23022 23022 (u % 8))
      (dispatch8 511 23022 23022 23038 23006 23021 23023 23023 23022 (u % 8))
      (dispatch8 511 23023 23023 23551 23551 23998 23998 23982 23966 (u % 8))
      (dispatch8 511 24014 24046 24046 24030 24045 23980 24033 24047 (u % 8))
      (dispatch8 511 24047 24575 24575 25022 25006 24990 25006 25070 (u % 8))
      (dispatch8 511 25004 25057 25071 25070 25599 26030 26030 26094 (u % 8))
      ((u % 64) / 8))
    (dispatch8 511
      (dispatch8 511 26095 26095 26095 26623 26623 27054 27119 27135 (u % 8))
      (dispatch8 511 27647 28143 28078 28671 28671 29166 29102 29695 (u % 8))
      (dispatch8 511 30126 30126 30719 30719 31136 31743 32160 32160 (u % 8))
      (dispatch8 511 33184 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      (dispatch8 511 511 511 511 511 511 511 511 511 (u % 8))
      ((u % 64) / 8))
    (u / 64)

/-- Topological longest-path rank `0..32` of node `u`. -/
def umt2Rank (u : Nat) : Nat := umt2Meta u / 1024
/-- Packed 10-bit isolation and `J`/`!J` family mask of node `u`. -/
def umt2Mask (u : Nat) : Nat := umt2Meta u % 1024
def hasBit (m pow2 : Nat) : Bool := (m / pow2) % 2 == 1
/-- True iff `S` is not reachable from `u`. -/
def isSFree (u : Nat) : Bool := hasBit (umt2Mask u) 1
/-- True iff `CHEN` is not reachable from `u`. -/
def isChenFree (u : Nat) : Bool := hasBit (umt2Mask u) 2
/-- True iff `DGK` is not reachable from `u`. -/
def isDgkFree (u : Nat) : Bool := hasBit (umt2Mask u) 4
/-- True iff `ZUCK` is not reachable from `u`. -/
def isZuckFree (u : Nat) : Bool := hasBit (umt2Mask u) 8
/-- True iff `QE` is not reachable from `u`. -/
def isQEFree (u : Nat) : Bool := hasBit (umt2Mask u) 16
/-- True iff `ZIP` is not reachable from `u`. -/
def isZipFree (u : Nat) : Bool := hasBit (umt2Mask u) 32
/-- True iff `U18` is not reachable from `u`. -/
def isU18Free (u : Nat) : Bool := hasBit (umt2Mask u) 64
/-- True iff `J35` is not reachable from `u`. -/
def isJ35Free (u : Nat) : Bool := hasBit (umt2Mask u) 128
/-- True iff `J46` is not reachable from `u`. -/
def isJ46Free (u : Nat) : Bool := hasBit (umt2Mask u) 256
/-- True iff `u` belongs to the `J` / `!J` chapter family. -/
def isJFamily (u : Nat) : Bool := hasBit (umt2Mask u) 512

end AtlasNodesAndRadix

/-! ## Section 3: Bucketed Dependency Edge Chunks (`1,601` Edges) & Certificates -/
section EdgeChunks

def edgesK14 : DirectedGraph := [(237,0), (238,16), (238,0), (239,17), (239,1), (239,2), (239,0),
  (239,16)]
def edgesK15 : DirectedGraph := [(240,18), (240,1), (240,0), (240,17), (241,58), (241,0),
  (242,59), (242,1), (242,2), (242,0), (242,58), (243,62), (243,1), (243,0), (243,59), (244,65),
  (244,0), (244,62), (245,69), (245,0), (246,82), (246,0), (247,91), (247,0), (248,180),
  (248,179), (248,0), (248,12), (249,183), (249,0), (250,216), (250,0), (251,236), (251,13),
  (252,238), (253,31), (253,0), (253,27), (253,238), (254,35), (254,238), (255,239)]
def edgesK16 : DirectedGraph := [(256,19), (256,240), (257,241), (258,60), (258,241), (258,57),
  (259,86), (259,241), (260,242), (261,243), (262,63), (262,243), (262,60), (263,244), (264,245),
  (265,246), (266,247), (267,92), (267,247), (268,248), (269,181), (269,248), (269,10), (270,233),
  (270,179), (270,248), (270,9), (270,237), (271,248), (271,210)]
def edgesK17 : DirectedGraph := [(272,249), (273,251), (274,253), (275,56), (275,238), (275,254),
  (275,51), (276,254), (276,4), (277,256), (278,20), (278,256), (279,258), (280,61), (280,258),
  (281,262), (282,267), (283,93), (283,247), (283,267), (284,133), (284,247), (284,267),
  (284,127), (285,98), (285,267), (286,269), (287,182), (287,248), (287,269)]
def edgesK18 : DirectedGraph := [(288,199), (288,269), (289,179), (289,9), (289,248), (289,270),
  (290,270), (291,275), (292,276), (293,278), (294,21), (294,278), (295,280), (296,64), (296,243),
  (296,262), (296,280), (297,81), (297,241), (297,258), (297,280), (297,79), (298,280), (299,283),
  (300,94), (300,247), (300,267), (300,283), (301,96), (301,247), (301,267), (301,283), (302,184),
  (302,269), (302,287), (302,249), (303,288)]
def edgesK19 : DirectedGraph := [(304,289), (305,186), (305,289), (305,248), (305,270), (305,8),
  (306,188), (306,289), (306,269), (307,194), (307,289), (307,10), (307,269), (308,196),
  (308,289), (308,248), (309,201), (309,289), (309,288), (310,204), (310,289), (310,270),
  (311,294), (312,22), (312,294), (313,66), (313,262), (313,296), (313,244), (314,83), (314,297),
  (314,246), (315,300), (316,106), (316,247), (316,267), (316,300), (317,127), (317,247),
  (317,267), (317,283), (317,300), (318,95), (318,247), (318,267), (318,283), (318,300),
  (319,301)]
def edgesK20 : DirectedGraph := [(320,97), (320,301), (321,102), (321,247), (321,301), (321,98),
  (322,302), (323,185), (323,289), (323,248), (323,287), (323,249), (323,302), (324,187),
  (324,305), (324,237), (325,289), (325,248), (325,306), (326,307), (327,195), (327,307),
  (327,12), (328,308), (329,197), (329,289), (329,308), (330,308), (331,202), (331,307),
  (331,288), (331,309), (332,205), (332,310), (333,312), (334,23), (334,256), (334,294),
  (334,312), (335,313)]
def edgesK21 : DirectedGraph := [(336,67), (336,296), (336,244), (336,313), (337,314), (338,84),
  (338,258), (338,297), (338,314), (339,316), (340,107), (340,283), (340,300), (340,316),
  (341,317), (342,128), (342,317), (343,129), (343,267), (343,317), (343,318), (344,134),
  (344,317), (344,284), (344,318), (345,320), (346,98), (346,247), (346,267), (346,301),
  (346,320), (346,4), (346,318), (346,285), (347,321), (348,103), (348,301), (348,321), (349,287),
  (349,249), (349,302), (349,323), (350,323), (351,305), (351,324)]
def edgesK22 : DirectedGraph := [(352,324), (353,324), (354,327), (355,329), (356,198), (356,248),
  (356,308), (356,329), (357,331), (358,203), (358,248), (358,309), (358,331), (359,310),
  (359,332), (360,332), (361,334), (362,24), (362,256), (362,278), (362,334), (363,336), (364,68),
  (364,262), (364,313), (364,336), (365,297), (365,246), (365,314), (365,338), (366,338),
  (367,340)]
def edgesK23 : DirectedGraph := [(368,108), (368,283), (368,300), (368,340), (369,128), (369,267),
  (369,317), (369,4), (369,318), (369,342), (370,136), (370,247), (370,267), (370,283), (370,317),
  (370,300), (370,342), (371,101), (371,301), (371,320), (371,343), (372,343), (373,284),
  (373,344), (374,344), (375,346), (376,99), (376,346), (377,348), (378,104), (378,321),
  (378,348), (378,318), (379,200), (379,349), (379,249), (379,302), (379,323), (379,288),
  (380,207), (380,269), (380,349), (380,249), (380,302), (380,323), (381,231), (381,269),
  (381,349), (381,249), (381,302), (381,323), (382,189), (382,248), (382,306), (382,351),
  (383,214), (383,351), (383,324)]
def edgesK24 : DirectedGraph := [(384,248), (384,306), (384,351), (385,356), (386,309), (386,331),
  (386,358), (387,358), (388,362), (389,25), (389,278), (389,294), (389,312), (389,334),
  (389,362), (390,364), (391,70), (391,336), (391,364), (391,245), (392,368), (393,109),
  (393,247), (393,267), (393,300), (393,368), (393,4), (394,369), (395,370), (396,137), (396,317),
  (396,369), (396,370), (396,4), (396,300), (396,318), (396,320), (396,348), (397,371), (398,135),
  (398,373), (398,344), (399,138), (399,373)]
def edgesK25 : DirectedGraph := [(400,376), (401,100), (401,267), (401,346), (401,376), (401,300),
  (402,378), (403,105), (403,247), (403,378), (403,5), (404,130), (404,321), (404,348), (404,378),
  (404,343), (405,177), (405,13), (405,247), (405,346), (405,343), (405,321), (405,378),
  (406,379), (407,206), (407,289), (407,379), (407,359), (407,332), (407,270), (408,208),
  (408,249), (408,302), (408,323), (408,380), (409,232), (409,302), (409,324), (409,381),
  (410,306), (410,382), (411,382), (412,190), (412,269), (412,324), (412,382), (412,182),
  (413,215), (413,351), (413,324), (413,383), (414,240), (414,256), (414,278), (414,294),
  (414,312), (414,334), (414,362), (414,389), (415,389)]
def edgesK26 : DirectedGraph := [(416,391), (417,71), (417,364), (417,245), (417,391), (418,393),
  (419,110), (419,267), (419,283), (419,300), (419,316), (419,340), (419,368), (419,393), (419,4),
  (419,318), (420,396), (421,341), (421,397), (422,372), (422,397), (423,398), (424,163),
  (424,247), (424,267), (424,373), (424,344), (424,161), (424,398), (424,285), (425,399),
  (426,139), (426,267), (426,373), (426,344), (426,370), (426,399), (426,318), (426,285),
  (426,398), (427,401), (428,131), (428,267), (428,301), (428,320), (428,401), (429,403),
  (430,404), (431,405)]
def edgesK27 : DirectedGraph := [(432,95), (432,247), (432,267), (432,283), (432,300), (432,359),
  (432,332), (432,407), (432,318), (433,407), (434,380), (434,408), (435,408), (436,381),
  (436,409), (437,409), (438,191), (438,269), (438,412), (439,383), (439,413), (440,413),
  (441,234), (441,14), (441,324), (441,413), (441,249), (441,327), (442,26), (442,414), (443,39),
  (443,414), (443,256), (443,278), (443,36), (443,27), (444,415), (444,255), (444,3), (444,414),
  (445,417), (446,72), (446,262), (446,336), (446,417), (447,419)]
def edgesK28 : DirectedGraph := [(448,111), (448,283), (448,300), (448,419), (449,424), (450,426),
  (451,140), (451,343), (451,370), (451,399), (451,426), (452,141), (452,373), (452,398),
  (452,426), (453,142), (453,426), (453,6), (454,132), (454,320), (454,401), (454,428), (455,432),
  (456,209), (456,434), (456,408), (457,210), (457,248), (457,434), (457,408), (458,350),
  (458,437), (459,438), (460,192), (460,248), (460,438), (461,441), (462,442), (463,27),
  (463,238), (463,442)]
def edgesK29 : DirectedGraph := [(464,40), (464,278), (464,294), (464,443), (465,446), (466,73),
  (466,417), (466,446), (467,112), (467,419), (467,448), (468,451), (469,452), (470,453),
  (471,428), (471,454), (472,454), (473,456), (474,456), (475,211), (475,434), (475,408),
  (475,456), (475,457), (476,460), (477,193), (477,269), (477,412), (477,438), (477,460),
  (478,28), (478,463), (479,464)]
def edgesK30 : DirectedGraph := [(480,41), (480,312), (480,464), (481,466), (482,74), (482,262),
  (482,336), (482,417), (482,466), (483,467), (484,113), (484,448), (484,467), (485,470),
  (485,429), (486,143), (486,301), (486,401), (486,317), (486,471), (486,454), (486,370),
  (486,426), (486,101), (486,348), (487,473), (487,433), (488,475), (489,212), (489,457),
  (489,475), (490,412), (490,438), (490,460), (490,477), (491,477), (492,29), (492,463),
  (492,478), (493,480), (494,42), (494,480), (495,482)]
def edgesK31 : DirectedGraph := [(496,75), (496,262), (496,466), (496,482), (497,484), (498,114),
  (498,448), (498,467), (498,484), (499,144), (499,267), (499,300), (499,301), (499,471),
  (499,454), (499,426), (499,486), (500,148), (500,401), (500,486), (501,457), (501,475),
  (501,489), (502,489), (503,213), (503,475), (503,489), (503,13), (504,219), (504,269),
  (504,249), (504,302), (504,324), (504,490), (504,438), (504,460), (504,477), (505,478),
  (505,492), (506,492), (507,494), (508,43), (508,334), (508,362), (508,464), (508,494),
  (509,496), (510,76), (510,243), (510,262), (510,466), (510,482), (510,496), (511,498)]
def edgesK32 : DirectedGraph := [(512,115), (512,448), (512,467), (512,484), (512,498), (513,499),
  (514,145), (514,317), (514,370), (514,486), (514,137), (514,499), (515,500), (516,216),
  (516,434), (516,408), (516,456), (516,501), (516,250), (517,503), (518,220), (518,501),
  (518,489), (518,504), (519,30), (519,238), (519,505), (519,492), (520,505), (521,508),
  (522,510), (523,77), (523,296), (523,313), (523,336), (523,364), (523,391), (523,417),
  (523,446), (523,466), (523,482), (523,496), (523,510), (524,510), (525,448), (525,467),
  (525,484), (525,498), (525,512), (526,512), (527,514)]
def edgesK33 : DirectedGraph := [(528,146), (528,301), (528,373), (528,486), (528,514), (528,348),
  (529,149), (529,370), (529,514), (529,500), (530,514), (531,217), (531,516), (532,518),
  (533,221), (533,324), (533,438), (533,460), (533,477), (533,504), (533,518), (534,519),
  (535,32), (535,238), (535,463), (535,253), (535,519), (536,296), (536,244), (536,313),
  (536,336), (536,364), (536,245), (536,391), (536,417), (536,446), (536,466), (536,482),
  (536,496), (536,510), (536,523), (537,523), (538,116), (538,525), (539,122), (539,283),
  (539,432), (539,525), (540,151), (540,419), (540,525), (540,467), (540,512), (541,153),
  (541,419), (541,525), (541,467), (541,512), (541,4), (542,155), (542,283), (542,525), (543,528)]
def edgesK34 : DirectedGraph := [(544,147), (544,401), (544,317), (544,514), (544,528), (545,529),
  (546,531), (547,218), (547,516), (547,531), (548,222), (548,249), (548,302), (548,460),
  (548,477), (548,518), (548,533), (549,463), (549,478), (549,492), (549,519), (549,253),
  (549,535), (550,535), (551,78), (551,241), (551,242), (551,258), (551,280), (551,523), (551,3),
  (551,536), (552,87), (552,243), (552,262), (552,536), (553,538), (554,117), (554,538),
  (555,123), (555,525), (555,539), (556,540), (557,541), (558,542), (559,156), (559,525),
  (559,512), (559,542)]
def edgesK35 : DirectedGraph := [(560,165), (560,247), (560,525), (560,542), (561,542), (562,544),
  (563,150), (563,471), (563,454), (563,486), (563,499), (563,514), (563,528), (563,544),
  (563,500), (563,529), (563,371), (564,516), (564,531), (564,547), (565,547), (566,533),
  (566,548), (567,548), (568,36), (568,549), (568,505), (568,492), (568,33), (569,33), (569,414),
  (569,442), (569,549), (570,551), (571,79), (571,241), (571,258), (571,280), (571,551),
  (571,536), (572,552), (573,88), (573,243), (573,262), (573,536), (573,523), (573,552),
  (573,280), (574,118), (574,538), (574,554), (575,555)]
def edgesK36 : DirectedGraph := [(576,124), (576,267), (576,316), (576,340), (576,368), (576,393),
  (576,467), (576,484), (576,498), (576,512), (576,539), (576,555), (577,555), (578,559),
  (579,161), (579,247), (579,300), (579,525), (579,343), (579,542), (579,559), (579,318),
  (580,166), (580,560), (581,486), (581,499), (581,514), (581,528), (581,544), (581,500),
  (581,529), (581,563), (582,563), (583,175), (583,301), (583,343), (583,373), (583,344),
  (583,398), (583,399), (583,426), (583,540), (583,14), (583,563), (584,223), (584,518),
  (584,566), (584,548), (585,566), (586,37), (586,568), (587,33), (587,239), (587,389), (587,442),
  (587,519), (587,535), (587,3), (587,569), (588,45), (588,256), (588,362), (588,389), (588,33),
  (588,569), (589,570), (589,276), (590,48), (590,238), (590,258), (590,280), (590,551),
  (590,571), (590,276), (590,17), (591,571)]
def edgesK37 : DirectedGraph := [(592,80), (592,258), (592,280), (592,523), (592,551), (592,571),
  (593,573), (594,574), (595,119), (595,554), (595,574), (596,120), (596,554), (596,574),
  (597,539), (597,555), (597,576), (598,576), (599,579), (600,162), (600,525), (600,542),
  (600,579), (601,173), (601,538), (601,540), (601,579), (601,571), (601,14), (602,580),
  (603,167), (603,542), (603,559), (603,560), (603,580), (604,168), (604,484), (604,560),
  (604,580), (604,498), (605,152), (605,267), (605,346), (605,343), (605,426), (605,376),
  (605,471), (605,369), (605,348), (605,451), (605,581), (605,499), (606,583), (607,504),
  (607,518), (607,533), (607,548), (607,584)]
def edgesK38 : DirectedGraph := [(608,584), (609,586), (610,587), (611,34), (611,238), (611,587),
  (612,38), (612,278), (612,389), (612,442), (612,505), (612,492), (612,519), (612,253),
  (612,535), (612,587), (612,568), (612,586), (613,588), (614,590), (615,49), (615,590), (615,3),
  (616,52), (616,238), (616,590), (616,3), (616,276), (616,51), (617,590), (618,578), (618,591),
  (619,592), (620,85), (620,241), (620,242), (620,280), (620,523), (620,571), (620,592),
  (620,365), (620,246), (620,314), (620,338), (620,3), (620,536), (621,595), (622,596), (623,121),
  (623,554), (623,574), (623,595), (623,596)]
def edgesK39 : DirectedGraph := [(624,172), (624,267), (624,432), (624,525), (624,597), (624,555),
  (624,576), (624,239), (624,389), (624,3), (624,414), (625,600), (626,164), (626,540), (626,579),
  (626,600), (626,424), (627,601), (628,603), (629,169), (629,247), (629,525), (629,560),
  (629,580), (629,603), (629,604), (630,605), (631,224), (631,438), (631,607), (631,518),
  (631,566), (631,548), (631,584), (631,456), (631,503), (631,13), (632,225), (632,438),
  (632,460), (632,477), (632,607), (632,518), (632,566), (632,548), (633,455), (633,610),
  (634,447), (634,610), (635,582), (635,610), (636,611), (637,35), (637,238), (637,587),
  (637,611), (637,4), (637,276), (637,292), (638,568), (638,586), (638,612), (639,612)]
def edgesK40 : DirectedGraph := [(640,615), (641,50), (641,590), (641,615), (641,3), (642,53),
  (642,590), (642,615), (642,3), (642,292), (642,51), (643,616), (644,54), (644,590), (644,615),
  (644,620), (644,3), (644,276), (644,51), (644,53), (645,620), (646,86), (646,241), (646,620),
  (646,259), (647,571), (647,620), (648,554), (648,574), (648,595), (648,596), (648,623),
  (649,623), (650,154), (650,525), (650,538), (650,623), (650,540), (650,541), (650,597),
  (651,623), (652,624), (653,626), (654,560), (654,580), (654,603), (654,604), (654,629),
  (655,604), (655,629)]
def edgesK41 : DirectedGraph := [(656,629), (657,631), (658,226), (658,501), (658,489), (658,518),
  (658,566), (658,548), (658,632), (659,637), (660,44), (660,442), (660,638), (660,586),
  (660,612), (660,464), (660,480), (660,494), (660,508), (661,610), (661,639), (661,570),
  (661,450), (662,641), (663,51), (663,641), (663,3), (663,254), (664,642), (665,644), (666,646),
  (667,89), (667,242), (667,551), (667,571), (667,592), (667,620), (667,646), (667,14), (667,13),
  (668,125), (668,419), (668,525), (668,512), (668,538), (668,648), (668,574), (668,623),
  (668,576), (668,7), (668,597), (669,157), (669,525), (669,542), (669,648), (669,559), (670,650),
  (671,627), (671,653), (671,645)]
def edgesK42 : DirectedGraph := [(672,170), (672,419), (672,525), (672,512), (672,538), (672,648),
  (672,623), (672,542), (672,600), (672,654), (672,580), (672,603), (672,655), (672,629),
  (672,426), (672,424), (672,318), (673,655), (674,658), (675,227), (675,632), (675,658),
  (676,443), (676,464), (676,480), (676,494), (676,508), (676,660), (677,660), (678,46),
  (678,238), (678,239), (678,587), (678,611), (678,637), (678,612), (678,660), (678,620),
  (678,426), (678,407), (678,346), (678,343), (678,499), (679,47), (679,239), (679,587),
  (679,660), (679,14), (679,13), (680,291), (680,662), (680,13), (681,663), (681,616), (682,666),
  (682,276), (683,667), (684,668), (685,126), (685,432), (685,574), (685,596), (685,623),
  (685,576), (685,668), (685,551), (685,571), (685,587), (685,637), (685,14), (686,174),
  (686,403), (686,538), (686,595), (686,623), (686,668), (686,453), (686,14), (687,158),
  (687,542), (687,669)]
def edgesK43 : DirectedGraph := [(688,672), (689,632), (689,658), (689,675), (690,675), (691,677),
  (691,591), (691,450), (691,449), (692,678), (693,679), (694,55), (694,644), (694,620), (694,3),
  (694,641), (694,681), (694,642), (694,678), (695,57), (695,551), (695,571), (695,592),
  (695,620), (695,646), (695,647), (695,589), (695,682), (696,685), (697,686), (698,159),
  (698,542), (698,669), (698,687), (699,688), (699,645), (700,228), (700,689), (700,658),
  (700,675), (701,15), (701,587), (701,611), (701,637), (701,612), (701,660), (701,615),
  (701,641), (701,681), (701,616), (701,642), (701,644), (701,694), (701,275), (701,676),
  (701,588), (701,678), (701,444), (702,694), (703,695), (703,551), (703,571), (703,620)]
def edgesK44 : DirectedGraph := [(704,669), (704,687), (704,698), (705,687), (705,698), (706,698),
  (707,700), (708,229), (708,269), (708,349), (708,249), (708,302), (708,323), (708,434),
  (708,408), (708,689), (708,658), (708,700), (709,701), (710,160), (710,542), (710,559),
  (710,704), (710,705), (710,698), (711,707), (711,433), (712,230), (712,379), (712,489),
  (712,708), (713,710), (714,171), (714,267), (714,432), (714,393), (714,419), (714,525),
  (714,512), (714,541), (714,559), (714,672), (714,587), (714,611), (714,551), (714,571),
  (714,620), (714,540), (714,710), (714,414), (714,239), (715,708), (715,712), (716,712),
  (717,415), (717,255), (717,3), (717,713), (717,591), (718,714), (719,235), (719,289), (719,323),
  (719,477), (719,356), (719,379), (719,407), (719,489), (719,413), (719,547), (719,584),
  (719,700), (719,712), (719,409), (719,8), (719,11), (719,327), (719,386), (719,715)]
def edgesK45 : DirectedGraph := [(720,652), (720,718), (720,645), (720,3), (721,627), (721,255),
  (721,260), (721,718), (721,652), (722,178), (722,323), (722,407), (722,489), (722,584),
  (722,700), (722,712), (722,409), (722,719), (723,719), (724,176), (724,432), (724,346),
  (724,419), (724,512), (724,623), (724,576), (724,685), (724,426), (724,453), (724,563),
  (724,710), (724,626), (724,672), (724,714), (724,624), (724,407), (724,700), (724,8), (724,11),
  (724,715), (724,356), (724,327), (724,646), (724,404), (724,396), (724,452), (724,605),
  (724,403), (724,371), (724,378), (724,451), (724,581), (724,633), (724,634), (724,720),
  (725,722), (726,90), (726,714), (726,624), (726,724), (726,452), (727,724), (728,726)]

/-- Flatten a list of edge chunks into a single `DirectedGraph`. -/
def flattenGraph : List DirectedGraph → DirectedGraph
  | [] => []
  | g :: gs => g ++ flattenGraph gs

/-- Partition of all 1,601 edges into 32 `u / 16` buckets (each `≤ 81` edges). -/
def umt2Buckets : List DirectedGraph :=
  [edgesK14, edgesK15, edgesK16, edgesK17, edgesK18, edgesK19, edgesK20, edgesK21, edgesK22,
   edgesK23, edgesK24, edgesK25, edgesK26, edgesK27, edgesK28, edgesK29, edgesK30, edgesK31,
   edgesK32, edgesK33, edgesK34, edgesK35, edgesK36, edgesK37, edgesK38, edgesK39, edgesK40,
   edgesK41, edgesK42, edgesK43, edgesK44, edgesK45]
/-- Complete 1,601-edge UMT-2 Dependency Atlas v2 edge list `(node, dependency)`. -/
def umt2Edges : DirectedGraph := flattenGraph umt2Buckets

private def nthGraph (d : DirectedGraph) : List DirectedGraph → Nat → DirectedGraph
  | [], _ => d
  | g :: _, 0 => g
  | _ :: gs, n + 1 => nthGraph d gs n
private def umt2Bucket16 (b : Nat) : DirectedGraph :=
  if b < 14 then [] else nthGraph [] umt2Buckets (b - 14)
private def hasEdgeFast (u v : Nat) : Bool := hasEdge (umt2Bucket16 (u / 16)) u v
private lemma mem_flattenGraph {g : DirectedGraph} {gs : List DirectedGraph}
    {e : Nat × Nat} (hg : g ∈ gs) (he : e ∈ g) : e ∈ flattenGraph gs := by
  induction gs with
  | nil => cases hg
  | cons a tl ih =>
    rcases List.mem_cons.mp hg with rfl | htl
    · exact List.mem_append.mpr (Or.inl he)
    · exact List.mem_append.mpr (Or.inr (ih htl))
private lemma all_flattenGraph (p : Nat × Nat → Bool) (gs : List DirectedGraph)
    (h : gs.all (fun g => g.all p) = true) : (flattenGraph gs).all p = true := by
  induction gs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact all_append_of_all h.1 (ih h.2)
private lemma nthGraph_mem_or_default (d : DirectedGraph) (gs : List DirectedGraph)
    (n : Nat) : nthGraph d gs n = d ∨ nthGraph d gs n ∈ gs := by
  induction gs generalizing n with
  | nil => exact Or.inl rfl
  | cons _ _ ih =>
    cases n with
    | zero => exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
    | succ k =>
      rcases ih k with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons.mpr (Or.inr h))
private lemma mem_umt2_of_hasEdgeFast {u v : Nat} (h : hasEdgeFast u v = true) :
    (u, v) ∈ umt2Edges := by
  unfold hasEdgeFast umt2Bucket16 at h
  by_cases hb : u / 16 < 14
  · simp only [hb, ↓reduceIte] at h; cases h
  · simp only [hb, ↓reduceIte] at h
    rcases nthGraph_mem_or_default [] umt2Buckets (u / 16 - 14) with heq | hmem
    · rw [heq] at h; cases h
    · exact mem_flattenGraph hmem (mem_of_hasEdge h)

private def validPathFast : List Nat → Bool
  | [] => false
  | [_] => true
  | u :: v :: rest => hasEdgeFast u v && validPathFast (v :: rest)

private lemma reachable_of_pathFast :
    ∀ (p : List Nat) (u v : Nat),
      p.head? = some u → p.getLast? = some v → validPathFast p = true →
      Reachable umt2Edges u v
  | [], _, _, hhead, _, _ => by cases hhead
  | [x], u, v, hhead, hlast, _ => by
    have h1 : x = u := Option.some.inj hhead
    have h2 : x = v := Option.some.inj hlast
    subst h1; subst h2; exact Reachable.refl _
  | x :: y :: rest, u, v, hhead, hlast, hvalid => by
    have h1 : x = u := Option.some.inj hhead; subst h1
    simp only [validPathFast, Bool.and_eq_true] at hvalid
    exact Reachable.step (mem_umt2_of_hasEdgeFast hvalid.1)
      (reachable_of_pathFast (y :: rest) y v rfl hlast hvalid.2)

private def checkPathTo (src t : Nat) (p : List Nat) : Bool :=
  decide (p.head? = some src) && decide (p.getLast? = some t) && validPathFast p

private def checkZippedTargets (src : Nat) : List Nat → List (List Nat) → Bool
  | [], [] => true
  | t :: ts, p :: ps => checkPathTo src t p && checkZippedTargets src ts ps
  | _, _ => false

private def checkZippedSources (target : Nat) : List Nat → List (List Nat) → Bool
  | [], [] => true
  | s :: ss, p :: ps => checkPathTo s target p && checkZippedSources target ss ps
  | _, _ => false

private lemma reachableAll_of_zipped {src : Nat} {targets : List Nat} (ps : List (List Nat))
    (h : checkZippedTargets src targets ps = true) : ReachableAll umt2Edges src targets := by
  induction targets generalizing ps with
  | nil => intro _ hx; cases hx
  | cons t ts ih =>
    cases ps with
    | nil => cases h
    | cons p ps' =>
      simp only [checkZippedTargets, checkPathTo, Bool.and_eq_true] at h
      intro x hx; rcases List.mem_cons.mp hx with rfl | hmem
      · exact reachable_of_pathFast p src _
          (of_decide_eq_true h.1.1.1) (of_decide_eq_true h.1.1.2) h.1.2
      · exact ih ps' h.2 x hmem

private lemma allReach_of_zipped {target : Nat} {sources : List Nat} (ps : List (List Nat))
    (h : checkZippedSources target sources ps = true) : AllReach umt2Edges sources target := by
  induction sources generalizing ps with
  | nil => intro _ hx; cases hx
  | cons s ss ih =>
    cases ps with
    | nil => cases h
    | cons p ps' =>
      simp only [checkZippedSources, checkPathTo, Bool.and_eq_true] at h
      intro x hx; rcases List.mem_cons.mp hx with rfl | hmem
      · exact reachable_of_pathFast p _ target
          (of_decide_eq_true h.1.1.1) (of_decide_eq_true h.1.1.2) h.1.2
      · exact ih ps' h.2 x hmem

private def edgeOk (e : Nat × Nat) : Bool :=
  let xu := umt2Meta e.1
  let xv := umt2Meta e.2
  let mu := xu % 1024
  let mv := xv % 1024
  decide (xv / 1024 < xu / 1024) &&
  (!hasBit mu 1 || hasBit mv 1) && (!hasBit mu 2 || hasBit mv 2) &&
  (!hasBit mu 4 || hasBit mv 4) && (!hasBit mu 8 || hasBit mv 8) &&
  (!hasBit mu 16 || hasBit mv 16) && (!hasBit mu 32 || hasBit mv 32) &&
  (!hasBit mu 64 || hasBit mv 64) && (!hasBit mu 128 || hasBit mv 128) &&
  (!hasBit mu 256 || hasBit mv 256)

private lemma all_cons_ok {α : Type*} {p : α → Bool} {a : α} {xs : List α}
    (ha : p a = true) (hxs : xs.all p = true) : (a :: xs).all p = true := by
  simp only [List.all_cons, Bool.and_eq_true]; exact ⟨ha, hxs⟩

private lemma k14_ok : edgesK14.all edgeOk = true := by decide
private lemma k15_ok : edgesK15.all edgeOk = true := by decide
private lemma k16_ok : edgesK16.all edgeOk = true := by decide
private lemma k17_ok : edgesK17.all edgeOk = true := by decide
private lemma k18_ok : edgesK18.all edgeOk = true := by decide
private lemma k19_ok : edgesK19.all edgeOk = true := by decide
private lemma k20_ok : edgesK20.all edgeOk = true := by decide
private lemma k21_ok : edgesK21.all edgeOk = true := by decide
private lemma k22_ok : edgesK22.all edgeOk = true := by decide
private lemma k23_ok : edgesK23.all edgeOk = true := by decide
private lemma k24_ok : edgesK24.all edgeOk = true := by decide
private lemma k25_ok : edgesK25.all edgeOk = true := by decide
private lemma k26_ok : edgesK26.all edgeOk = true := by decide
private lemma k27_ok : edgesK27.all edgeOk = true := by decide
private lemma k28_ok : edgesK28.all edgeOk = true := by decide
private lemma k29_ok : edgesK29.all edgeOk = true := by decide
private lemma k30_ok : edgesK30.all edgeOk = true := by decide
private lemma k31_ok : edgesK31.all edgeOk = true := by decide
private lemma k32_ok : edgesK32.all edgeOk = true := by decide
private lemma k33_ok : edgesK33.all edgeOk = true := by decide
private lemma k34_ok : edgesK34.all edgeOk = true := by decide
private lemma k35_ok : edgesK35.all edgeOk = true := by decide
private lemma k36_ok : edgesK36.all edgeOk = true := by decide
private lemma k37_ok : edgesK37.all edgeOk = true := by decide
private lemma k38_ok : edgesK38.all edgeOk = true := by decide
private lemma k39_ok : edgesK39.all edgeOk = true := by decide
private lemma k40_ok : edgesK40.all edgeOk = true := by decide
private lemma k41_ok : edgesK41.all edgeOk = true := by decide
private lemma k42_ok : edgesK42.all edgeOk = true := by decide
private lemma k43_ok : edgesK43.all edgeOk = true := by decide
private lemma k44_ok : edgesK44.all edgeOk = true := by decide
private lemma k45_ok : edgesK45.all edgeOk = true := by decide
private lemma umt2_edges_ok : umt2Edges.all edgeOk = true := by
  refine all_flattenGraph edgeOk umt2Buckets ?_; unfold umt2Buckets
  exact all_cons_ok k14_ok (all_cons_ok k15_ok (all_cons_ok k16_ok (all_cons_ok k17_ok (
    all_cons_ok k18_ok (all_cons_ok k19_ok (all_cons_ok k20_ok (all_cons_ok k21_ok (
    all_cons_ok k22_ok (all_cons_ok k23_ok (all_cons_ok k24_ok (all_cons_ok k25_ok (
    all_cons_ok k26_ok (all_cons_ok k27_ok (all_cons_ok k28_ok (all_cons_ok k29_ok (
    all_cons_ok k30_ok (all_cons_ok k31_ok (all_cons_ok k32_ok (all_cons_ok k33_ok (
    all_cons_ok k34_ok (all_cons_ok k35_ok (all_cons_ok k36_ok (all_cons_ok k37_ok (
    all_cons_ok k38_ok (all_cons_ok k39_ok (all_cons_ok k40_ok (all_cons_ok k41_ok (
    all_cons_ok k42_ok (all_cons_ok k43_ok (all_cons_ok k44_ok (all_cons_ok k45_ok
    rfl)))))))))))))))))))))))))))))))
private lemma umt2_edgeOk_mem {e : Nat × Nat} (he : e ∈ umt2Edges) : edgeOk e = true :=
  mem_of_all umt2_edges_ok e he

/-- Strict topological rank descent across all 1,601 edges of `umt2Edges`. -/
theorem umt2_rank_lt : ∀ e ∈ umt2Edges, umt2Rank e.2 < umt2Rank e.1 := by
  intro e he; have h := umt2_edgeOk_mem he
  simp only [edgeOk, Bool.and_eq_true] at h; exact of_decide_eq_true h.1.1.1.1.1.1.1.1.1

private lemma isSFree_closed :
    ∀ e ∈ umt2Edges, isSFree e.1 = true → isSFree e.2 = true := by
  intro e he h1; have h := umt2_edgeOk_mem he
  simp only [edgeOk, Bool.and_eq_true] at h; exact bool_imp_of_not_or h.1.1.1.1.1.1.1.1.2 h1
private lemma isChenFree_closed :
    ∀ e ∈ umt2Edges, isChenFree e.1 = true → isChenFree e.2 = true := by
  intro e he h1; have h := umt2_edgeOk_mem he
  simp only [edgeOk, Bool.and_eq_true] at h; exact bool_imp_of_not_or h.1.1.1.1.1.1.1.2 h1
private lemma isDgkFree_closed :
    ∀ e ∈ umt2Edges, isDgkFree e.1 = true → isDgkFree e.2 = true := by
  intro e he h1; have h := umt2_edgeOk_mem he
  simp only [edgeOk, Bool.and_eq_true] at h; exact bool_imp_of_not_or h.1.1.1.1.1.1.2 h1
private lemma isZuckFree_closed :
    ∀ e ∈ umt2Edges, isZuckFree e.1 = true → isZuckFree e.2 = true := by
  intro e he h1; have h := umt2_edgeOk_mem he
  simp only [edgeOk, Bool.and_eq_true] at h; exact bool_imp_of_not_or h.1.1.1.1.1.2 h1
private lemma isQEFree_closed :
    ∀ e ∈ umt2Edges, isQEFree e.1 = true → isQEFree e.2 = true := by
  intro e he h1; have h := umt2_edgeOk_mem he
  simp only [edgeOk, Bool.and_eq_true] at h; exact bool_imp_of_not_or h.1.1.1.1.2 h1
private lemma isZipFree_closed :
    ∀ e ∈ umt2Edges, isZipFree e.1 = true → isZipFree e.2 = true := by
  intro e he h1; have h := umt2_edgeOk_mem he
  simp only [edgeOk, Bool.and_eq_true] at h; exact bool_imp_of_not_or h.1.1.1.2 h1
private lemma isU18Free_closed :
    ∀ e ∈ umt2Edges, isU18Free e.1 = true → isU18Free e.2 = true := by
  intro e he h1; have h := umt2_edgeOk_mem he
  simp only [edgeOk, Bool.and_eq_true] at h; exact bool_imp_of_not_or h.1.1.2 h1
private lemma isJ35Free_closed :
    ∀ e ∈ umt2Edges, isJ35Free e.1 = true → isJ35Free e.2 = true := by
  intro e he h1; have h := umt2_edgeOk_mem he
  simp only [edgeOk, Bool.and_eq_true] at h; exact bool_imp_of_not_or h.1.2 h1
private lemma isJ46Free_closed :
    ∀ e ∈ umt2Edges, isJ46Free e.1 = true → isJ46Free e.2 = true := by
  intro e he h1; have h := umt2_edgeOk_mem he
  simp only [edgeOk, Bool.and_eq_true] at h; exact bool_imp_of_not_or h.2 h1

private def nodeJOk (u : Nat) : Bool := !isJFamily u || (isSFree u && isQEFree u)
private def check8 (P : Nat → Bool) (base : Nat) : Bool :=
  P base && P (base + 1) && P (base + 2) && P (base + 3) &&
  P (base + 4) && P (base + 5) && P (base + 6) && P (base + 7)
private def check64 (P : Nat → Bool) (base : Nat) : Bool :=
  check8 P base && check8 P (base + 8) && check8 P (base + 16) &&
  check8 P (base + 24) && check8 P (base + 32) && check8 P (base + 40) &&
  check8 P (base + 48) && check8 P (base + 56)

private lemma forall_lt_8_of_check8 (P : Nat → Bool) (base : Nat)
    (h : check8 P base = true) : ∀ k, k < 8 → P (base + k) = true := by
  simp only [check8, Bool.and_eq_true] at h; intro k hk
  match k with
  | 0 => exact h.1.1.1.1.1.1.1 | 1 => exact h.1.1.1.1.1.1.2
  | 2 => exact h.1.1.1.1.1.2   | 3 => exact h.1.1.1.1.2
  | 4 => exact h.1.1.1.2     | 5 => exact h.1.1.2
  | 6 => exact h.1.2         | 7 => exact h.2
  | _ + 8 => exact absurd hk (by omega)

private lemma check8_at (P : Nat → Bool) (base u : Nat) (hc : check8 P base = true)
    (hlo : base ≤ u) (hhi : u < base + 8) : P u = true := by
  have hu : u = base + (u - base) := by omega
  rw [hu]; exact forall_lt_8_of_check8 P base hc (u - base) (by omega)

private lemma forall_lt_64_of_check64 (P : Nat → Bool) (base : Nat)
    (hc : check64 P base = true) : ∀ k, k < 64 → P (base + k) = true := by
  simp only [check64, Bool.and_eq_true] at hc; intro k hk
  have hq : k / 8 = 0 ∨ k / 8 = 1 ∨ k / 8 = 2 ∨ k / 8 = 3 ∨
            k / 8 = 4 ∨ k / 8 = 5 ∨ k / 8 = 6 ∨ k / 8 = 7 := by omega
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq
  · exact check8_at P base (base + k) hc.1.1.1.1.1.1.1 (by omega) (by omega)
  · exact check8_at P (base + 8) (base + k) hc.1.1.1.1.1.1.2 (by omega) (by omega)
  · exact check8_at P (base + 16) (base + k) hc.1.1.1.1.1.2 (by omega) (by omega)
  · exact check8_at P (base + 24) (base + k) hc.1.1.1.1.2 (by omega) (by omega)
  · exact check8_at P (base + 32) (base + k) hc.1.1.1.2 (by omega) (by omega)
  · exact check8_at P (base + 40) (base + k) hc.1.1.2 (by omega) (by omega)
  · exact check8_at P (base + 48) (base + k) hc.1.2 (by omega) (by omega)
  · exact check8_at P (base + 56) (base + k) hc.2 (by omega) (by omega)

private lemma check64_at (base u : Nat) (hc : check64 nodeJOk base = true)
    (hlo : base ≤ u) (hhi : u < base + 64) : nodeJOk u = true := by
  have hu : u = base + (u - base) := by omega
  rw [hu]; exact forall_lt_64_of_check64 nodeJOk base hc (u - base) (by omega)

private lemma a8 {b0 b1 b2 b3 b4 b5 b6 b7 : Bool}
    (h0 : b0 = true) (h1 : b1 = true) (h2 : b2 = true) (h3 : b3 = true)
    (h4 : b4 = true) (h5 : b5 = true) (h6 : b6 = true) (h7 : b7 = true) :
    (b0 && b1 && b2 && b3 && b4 && b5 && b6 && b7) = true := by
  rw [h0, h1, h2, h3, h4, h5, h6, h7]; rfl

private lemma j_block0_ok : check64 nodeJOk 0 = true :=
  a8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma j_block1_ok : check64 nodeJOk 64 = true :=
  a8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma j_block2_ok : check64 nodeJOk 128 = true :=
  a8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma j_block3_ok : check64 nodeJOk 192 = true :=
  a8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma j_block4_ok : check64 nodeJOk 256 = true :=
  a8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma j_block5_ok : check64 nodeJOk 320 = true :=
  a8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma j_block6_ok : check64 nodeJOk 384 = true :=
  a8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma j_block7_ok : check64 nodeJOk 448 = true :=
  a8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma j_block8_ok : check64 nodeJOk 512 = true :=
  a8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma j_block9_ok : check64 nodeJOk 576 = true :=
  a8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma j_block10_ok : check64 nodeJOk 640 = true :=
  a8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma j_block11_ok : check64 nodeJOk 704 = true :=
  a8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma nodeJOk_all (u : Nat) : nodeJOk u = true := by
  by_cases hu : u < 768
  · have hq : u / 64 = 0 ∨ u / 64 = 1 ∨ u / 64 = 2 ∨ u / 64 = 3 ∨
              u / 64 = 4 ∨ u / 64 = 5 ∨ u / 64 = 6 ∨ u / 64 = 7 ∨
              u / 64 = 8 ∨ u / 64 = 9 ∨ u / 64 = 10 ∨ u / 64 = 11 := by omega
    rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
    · exact check64_at 0 u j_block0_ok (by omega) (by omega)
    · exact check64_at 64 u j_block1_ok (by omega) (by omega)
    · exact check64_at 128 u j_block2_ok (by omega) (by omega)
    · exact check64_at 192 u j_block3_ok (by omega) (by omega)
    · exact check64_at 256 u j_block4_ok (by omega) (by omega)
    · exact check64_at 320 u j_block5_ok (by omega) (by omega)
    · exact check64_at 384 u j_block6_ok (by omega) (by omega)
    · exact check64_at 448 u j_block7_ok (by omega) (by omega)
    · exact check64_at 512 u j_block8_ok (by omega) (by omega)
    · exact check64_at 576 u j_block9_ok (by omega) (by omega)
    · exact check64_at 640 u j_block10_ok (by omega) (by omega)
    · exact check64_at 704 u j_block11_ok (by omega) (by omega)
  · have hge : 12 ≤ u / 64 := by omega
    have hmeta : umt2Meta u = 511 := by
      dsimp only [umt2Meta]; exact dispatch12_of_ge _ _ _ _ _ _ _ _ _ _ _ _ _ hge
    simp only [nodeJOk, isJFamily, isSFree, isQEFree, umt2Mask, hmeta, hasBit]; decide

/-- Every node in the `J` / `!J` family is both `S`-free and `QE`-free. -/
theorem isJFamily_implies_isSFree_and_isQEFree (u : Nat) (hu : isJFamily u = true) :
    isSFree u = true ∧ isQEFree u = true := by
  have hok := nodeJOk_all u
  simp only [nodeJOk, hu, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok
  exact hok

end EdgeChunks

/-! ## Section 4: Required Acyclicity, Isolation & Witness Path Theorems -/
section AtlasTheorems

/-- The full 729-node, 1,601-edge UMT-2 Dependency DAG v2 is completely acyclic. -/
theorem umt2_dag_acyclic : ∀ u : Nat, ¬ ReachablePlus umt2Edges u u :=
  acyclic_of_rank_lt umt2Edges umt2Rank umt2_rank_lt

/-- `S` is excluded from every node in the `J` / `!J` family. -/
theorem s_excluded_from_J :
    ∀ u : Nat, isJFamily u = true → ¬ Reachable umt2Edges u NodeId.S := by
  intro u hu
  refine not_reachable_of_closed_pred umt2Edges isSFree isSFree_closed
    (isJFamily_implies_isSFree_and_isQEFree u hu).1 ?_
  decide

/-- `QE` is excluded from every node in the `J` / `!J` family. -/
theorem qe_excluded_from_J :
    ∀ u : Nat, isJFamily u = true → ¬ Reachable umt2Edges u NodeId.QE := by
  intro u hu
  refine not_reachable_of_closed_pred umt2Edges isQEFree isQEFree_closed
    (isJFamily_implies_isSFree_and_isQEFree u hu).2 ?_
  decide

private lemma not_reach_rank {u v : Nat} (hne : u ≠ v) (hle : umt2Rank u ≤ umt2Rank v) :
    ¬ Reachable umt2Edges u v :=
  not_reachable_of_rank_le umt2Edges umt2Rank umt2_rank_lt hne hle

/-- Complete `S`-reachability and `S`-isolation theorems across U, E, M, J, and side sinks. -/
theorem s_isolation_theorems :
    AllReach umt2Edges
      [NodeId.U18, NodeId.E28, NodeId.M81, NodeId.M82, NodeId.side_U_327, NodeId.side_M_222,
       NodeId.side_M_1493, NodeId.side_M_1909]
      NodeId.S ∧
    NoneReaches umt2Edges
      [NodeId.U03, NodeId.bang_U03, NodeId.U10, NodeId.U18_q, NodeId.U20_eff, NodeId.U30,
       NodeId.U41, NodeId.E07, NodeId.bang_E07, NodeId.E20, NodeId.bang_E24, NodeId.E29_zero,
       NodeId.M05, NodeId.M20, NodeId.M34, NodeId.M35, NodeId.bang_M35, NodeId.M37, NodeId.M39,
       NodeId.M49, NodeId.M60, NodeId.M66, NodeId.bang_M67, NodeId.M75, NodeId.M80, NodeId.J50]
      NodeId.S ∧
    (∀ u : Nat, isJFamily u = true → ¬ Reachable umt2Edges u NodeId.S) := by
  refine ⟨?_, ?_, s_excluded_from_J⟩
  · apply allReach_of_zipped
      [[587, 239, 2], [620, 242, 2], [714, 239, 2], [624, 239, 2], [444, 255, 239, 2],
       [633, 610, 587, 239, 2], [635, 610, 587, 239, 2], [699, 645, 620, 242, 2]]
    decide
  · apply noneReaches_of_closed_pred umt2Edges isSFree isSFree_closed <;> decide

/-- Isolation certificates for `CHEN`, `DGK`, `ZUCK`, `QE`, and `ZIP`. -/
theorem chen_dgk_zuck_qe_isolation :
    Reachable umt2Edges NodeId.M35 NodeId.CHEN ∧
    NoneReaches umt2Edges
      [NodeId.U18, NodeId.U29, NodeId.E28, NodeId.M49, NodeId.M81, NodeId.M82, NodeId.J50]
      NodeId.CHEN ∧
    NoneReaches umt2Edges
      [NodeId.U18, NodeId.U29, NodeId.E28, NodeId.M49, NodeId.M81, NodeId.M82, NodeId.J50]
      NodeId.DGK ∧
    NoneReaches umt2Edges
      [NodeId.U18, NodeId.U29, NodeId.E28, NodeId.M49, NodeId.M81, NodeId.M82, NodeId.J50]
      NodeId.ZUCK ∧
    ¬ Reachable umt2Edges NodeId.M49 NodeId.QE ∧
    (∀ u : Nat, isJFamily u = true → ¬ Reachable umt2Edges u NodeId.QE) ∧
    NoneReaches umt2Edges [NodeId.M49, NodeId.bang_J51] NodeId.ZIP := by
  refine ⟨?_, ?_, ?_, ?_, ?_, qe_excluded_from_J, ?_⟩
  · exact reachable_of_pathFast [668, 7] NodeId.M35 NodeId.CHEN rfl rfl (by decide)
  · apply noneReaches_of_closed_pred umt2Edges isChenFree isChenFree_closed <;> decide
  · apply noneReaches_of_closed_pred umt2Edges isDgkFree isDgkFree_closed <;> decide
  · apply noneReaches_of_closed_pred umt2Edges isZuckFree isZuckFree_closed <;> decide
  · apply not_reachable_of_closed_pred umt2Edges isQEFree isQEFree_closed <;> decide
  · apply noneReaches_of_closed_pred umt2Edges isZipFree isZipFree_closed <;> decide

/-- Verified witness paths and negative non-reverse checks across `U`, `E`, `M`, `J`. -/
theorem key_dag_paths :
    ReachableAll umt2Edges NodeId.side_U_327
      [NodeId.S, NodeId.U10, NodeId.bang_U03, NodeId.U02, NodeId.HALT] ∧
    ReachableAll umt2Edges NodeId.U30
      [NodeId.U18_q, NodeId.U11, NodeId.U15, NodeId.U16, NodeId.U17] ∧
    ReachableAll umt2Edges NodeId.U41 [NodeId.U20_limit, NodeId.at_U36] ∧
    Reachable umt2Edges NodeId.bang_U13 NodeId.U14 ∧
    Reachable umt2Edges NodeId.U17 NodeId.U15 ∧
    ReachableAll umt2Edges NodeId.U40 [NodeId.U35, NodeId.U36, NodeId.U38] ∧
    ReachableAll umt2Edges NodeId.E07 [NodeId.E03, NodeId.E04] ∧
    Reachable umt2Edges NodeId.E31 NodeId.E04 ∧
    Reachable umt2Edges NodeId.E22_full NodeId.E28 ∧
    ReachableAll umt2Edges NodeId.side_E_582 [NodeId.E21, NodeId.U20_eff] ∧
    ReachableAll umt2Edges NodeId.side_E_768 [NodeId.E29, NodeId.U20_eff] ∧
    ReachableAll umt2Edges NodeId.M86
      [NodeId.DGK, NodeId.A1, NodeId.AUX49, NodeId.J17, NodeId.J20, NodeId.bang_J51, NodeId.M11,
       NodeId.M14, NodeId.M15, NodeId.M40, NodeId.M47, NodeId.M50, NodeId.M51, NodeId.M62,
       NodeId.E29, NodeId.bang_M53, NodeId.side_M_222, NodeId.side_M_575, NodeId.side_M_1958] ∧
    ReachableAll umt2Edges NodeId.M87
      [NodeId.ZIP, NodeId.M01, NodeId.M08, NodeId.M39, NodeId.M12, NodeId.M14] ∧
    ReachableAll umt2Edges NodeId.M11 [NodeId.M39, NodeId.M04] ∧
    Reachable umt2Edges NodeId.M39 NodeId.M37 ∧
    Reachable umt2Edges NodeId.M37 NodeId.M04 ∧
    Reachable umt2Edges NodeId.bang_M68 NodeId.M69 ∧
    ReachableAll umt2Edges NodeId.bang_M67 [NodeId.M66, NodeId.bang_M27] ∧
    ReachableAll umt2Edges NodeId.bang_M53 [NodeId.M13, NodeId.M56] ∧
    Reachable umt2Edges NodeId.bang_M78 NodeId.M79 ∧
    Reachable umt2Edges NodeId.M20 NodeId.M05_calc ∧
    ReachableAll umt2Edges NodeId.M26 [NodeId.M22, NodeId.M23, NodeId.M24, NodeId.M25] ∧
    ReachableAll umt2Edges NodeId.M46 [NodeId.M04, NodeId.M38_mix] ∧
    ReachableAll umt2Edges NodeId.M47 [NodeId.M04, NodeId.M05_calc, NodeId.M07, NodeId.M13] ∧
    ReachableAll umt2Edges NodeId.M49 [NodeId.M05_calc, NodeId.M08_causal, NodeId.M45] ∧
    Reachable umt2Edges NodeId.M56 NodeId.M13 ∧
    ReachableAll umt2Edges NodeId.M62
      [NodeId.M09, NodeId.M41, NodeId.M38, NodeId.M13, NodeId.M50, NodeId.M53] ∧
    Reachable umt2Edges NodeId.M64 NodeId.bang_M32 ∧
    Reachable umt2Edges NodeId.M71 NodeId.M05_calc ∧
    ReachableAll umt2Edges NodeId.M80 [NodeId.M49, NodeId.M73, NodeId.M05_calc] ∧
    ReachableAll umt2Edges NodeId.M81 [NodeId.M61, NodeId.M70] ∧
    ReachableAll umt2Edges NodeId.M82 [NodeId.bang_U03, NodeId.bang_M32, NodeId.U02] ∧
    ReachableAll umt2Edges NodeId.side_M_1958 [NodeId.M81, NodeId.E28, NodeId.HALT] ∧
    Reachable umt2Edges NodeId.side_M_222 NodeId.U18 ∧
    Reachable umt2Edges NodeId.side_M_1493 NodeId.U18 ∧
    Reachable umt2Edges NodeId.side_M_1909 NodeId.E28 ∧
    ReachableAll umt2Edges NodeId.side_M_998 [NodeId.M11, NodeId.M39] ∧
    ReachableAll umt2Edges NodeId.J11_pair [NodeId.J02, NodeId.J10, NodeId.bang_J08] ∧
    ReachableAll umt2Edges NodeId.J11_upper [NodeId.J01, NodeId.J02, NodeId.J10] ∧
    ReachableAll umt2Edges NodeId.J11 [NodeId.bang_J08, NodeId.J09] ∧
    Reachable umt2Edges NodeId.J09 NodeId.GREEDY ∧
    Reachable umt2Edges NodeId.J16 NodeId.J03 ∧
    Reachable umt2Edges NodeId.J17 NodeId.ADUAL ∧
    Reachable umt2Edges NodeId.J02 NodeId.ADUAL ∧
    Reachable umt2Edges NodeId.bang_J43 NodeId.J44 ∧
    ReachableAll umt2Edges NodeId.bang_J51 [NodeId.J50, NodeId.J52] ∧
    Reachable umt2Edges NodeId.J51 NodeId.J50 ∧
    Reachable umt2Edges NodeId.J55 NodeId.GREEDY ∧
    Reachable umt2Edges NodeId.J38 NodeId.J39_bound ∧
    Reachable umt2Edges NodeId.side_J_1415 NodeId.J28 ∧
    ReachableAll umt2Edges NodeId.J57 [NodeId.J17, NodeId.bang_J23, NodeId.J16, NodeId.bang_J51] ∧
    ¬ Reachable umt2Edges NodeId.M39 NodeId.M11 ∧
    ¬ Reachable umt2Edges NodeId.M82 NodeId.E28 ∧
    ¬ Reachable umt2Edges NodeId.E28 NodeId.U18 ∧
    ¬ Reachable umt2Edges NodeId.J11_upper NodeId.bang_J08 ∧
    ¬ Reachable umt2Edges NodeId.J55 NodeId.J09 ∧
    ¬ Reachable umt2Edges NodeId.J39_bound NodeId.J38 ∧
    NoneReaches umt2Edges [NodeId.bang_J51] NodeId.J35 ∧
    NoneReaches umt2Edges [NodeId.bang_J51] NodeId.J46 ∧
    NoneReaches umt2Edges [NodeId.bang_J51] NodeId.ZIP ∧
    ¬ Reachable umt2Edges NodeId.E22 NodeId.E28 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply reachableAll_of_zipped
      [[444, 255, 239, 2], [444, 415, 389], [444, 414], [444, 255, 239], [444, 3]]
    decide
  · apply reachableAll_of_zipped
      [[588, 569], [588, 569, 442], [588, 569, 549, 519], [588, 569, 549, 253],
       [588, 569, 549, 535]]
    decide
  · apply reachableAll_of_zipped [[275, 254], [275, 51]]; decide
  · exact reachable_of_pathFast [505, 492] NodeId.bang_U13 NodeId.U14 rfl rfl (by decide)
  · exact reachable_of_pathFast [535, 519] NodeId.U17 NodeId.U15 rfl rfl (by decide)
  · apply reachableAll_of_zipped [[694, 641], [694, 681, 663], [694, 642]]; decide
  · apply reachableAll_of_zipped [[296, 280, 258], [296, 280]]; decide
  · exact reachable_of_pathFast [573, 280] NodeId.E31 NodeId.E04 rfl rfl (by decide)
  · exact reachable_of_pathFast [647, 620] NodeId.E22_full NodeId.E28 rfl rfl (by decide)
  · apply reachableAll_of_zipped [[589, 570, 551], [589, 276]]; decide
  · apply reachableAll_of_zipped [[682, 666, 646], [682, 276]]; decide
  · apply reachableAll_of_zipped
      [[724, 403, 5], [724, 8], [724, 11], [724, 327], [724, 356], [724, 715], [724, 371],
       [724, 378], [724, 403], [724, 404], [724, 396], [724, 451], [724, 452], [724, 605],
       [724, 646], [724, 581], [724, 633], [724, 634], [724, 720]]
    decide
  · apply reachableAll_of_zipped
      [[405, 13], [405, 247], [405, 346], [405, 343], [405, 321], [405, 378]]
    decide
  · apply reachableAll_of_zipped [[371, 343], [371, 343, 317, 300]]; decide
  · exact reachable_of_pathFast [343, 317] NodeId.M39 NodeId.M37 rfl rfl (by decide)
  · exact reachable_of_pathFast [317, 300] NodeId.M37 NodeId.M04 rfl rfl (by decide)
  · exact reachable_of_pathFast [705, 698] NodeId.bang_M68 NodeId.M69 rfl rfl (by decide)
  · apply reachableAll_of_zipped [[704, 669, 559], [704, 669, 648]]; decide
  · apply reachableAll_of_zipped [[581, 486, 348], [581, 528]]; decide
  · exact reachable_of_pathFast [655, 629] NodeId.bang_M78 NodeId.M79 rfl rfl (by decide)
  · exact reachable_of_pathFast [419, 318] NodeId.M20 NodeId.M05_calc rfl rfl (by decide)
  · apply reachableAll_of_zipped
      [[538, 525, 467], [538, 525, 484], [538, 525, 498], [538, 525, 512]]
    decide
  · apply reachableAll_of_zipped [[370, 300], [370, 342]]; decide
  · apply reachableAll_of_zipped [[396, 300], [396, 318], [396, 320], [396, 348]]; decide
  · apply reachableAll_of_zipped [[426, 318], [426, 285], [426, 398]]; decide
  · exact reachable_of_pathFast [528, 348] NodeId.M56 NodeId.M13 rfl rfl (by decide)
  · apply reachableAll_of_zipped
      [[605, 376], [605, 471, 428], [605, 369], [605, 348], [605, 451], [605, 581, 486]]
    decide
  · exact reachable_of_pathFast [650, 597] NodeId.M64 NodeId.bang_M32 rfl rfl (by decide)
  · exact reachable_of_pathFast [579, 318] NodeId.M71 NodeId.M05_calc rfl rfl (by decide)
  · apply reachableAll_of_zipped [[672, 426], [672, 424], [672, 318]]; decide
  · apply reachableAll_of_zipped [[714, 540], [714, 710]]; decide
  · apply reachableAll_of_zipped [[624, 414], [624, 597], [624, 239]]; decide
  · apply reachableAll_of_zipped [[720, 718, 714], [720, 645, 620], [720, 3]]; decide
  · exact reachable_of_pathFast [633, 610, 587] NodeId.side_M_222 NodeId.U18 rfl rfl (by decide)
  · exact reachable_of_pathFast [635, 610, 587] NodeId.side_M_1493 NodeId.U18 rfl rfl (by decide)
  · exact reachable_of_pathFast [699, 645, 620] NodeId.side_M_1909 NodeId.E28 rfl rfl (by decide)
  · apply reachableAll_of_zipped [[422, 397, 371], [422, 372, 343]]; decide
  · apply reachableAll_of_zipped [[384, 248], [384, 306], [384, 351]]; decide
  · apply reachableAll_of_zipped [[325, 289], [325, 248], [325, 306]]; decide
  · apply reachableAll_of_zipped [[382, 351], [382, 351, 324]]; decide
  · exact reachable_of_pathFast [324, 237] NodeId.J09 NodeId.GREEDY rfl rfl (by decide)
  · exact reachable_of_pathFast [307, 269] NodeId.J16 NodeId.J03 rfl rfl (by decide)
  · exact reachable_of_pathFast [327, 12] NodeId.J17 NodeId.ADUAL rfl rfl (by decide)
  · exact reachable_of_pathFast [248, 12] NodeId.J02 NodeId.ADUAL rfl rfl (by decide)
  · exact reachable_of_pathFast [566, 548] NodeId.bang_J43 NodeId.J44 rfl rfl (by decide)
  · apply reachableAll_of_zipped [[715, 708, 700], [715, 712]]; decide
  · exact reachable_of_pathFast [708, 700] NodeId.J51 NodeId.J50 rfl rfl (by decide)
  · exact reachable_of_pathFast [270, 237] NodeId.J55 NodeId.GREEDY rfl rfl (by decide)
  · exact reachable_of_pathFast [516, 250] NodeId.J38 NodeId.J39_bound rfl rfl (by decide)
  · exact reachable_of_pathFast [711, 433, 407] NodeId.side_J_1415 NodeId.J28 rfl rfl (by decide)
  · apply reachableAll_of_zipped [[719, 327], [719, 386], [719, 327, 307], [719, 715]]; decide
  · apply not_reach_rank <;> decide
  · apply not_reach_rank <;> decide
  · apply not_reachable_of_closed_pred umt2Edges isU18Free isU18Free_closed <;> decide
  · apply not_reach_rank <;> decide
  · apply not_reach_rank <;> decide
  · apply not_reach_rank <;> decide
  · apply noneReaches_of_closed_pred umt2Edges isJ35Free isJ35Free_closed <;> decide
  · apply noneReaches_of_closed_pred umt2Edges isJ46Free isJ46Free_closed <;> decide
  · apply noneReaches_of_closed_pred umt2Edges isZipFree isZipFree_closed <;> decide
  · apply not_reach_rank <;> decide

end AtlasTheorems
end Ch02

export Ch02 (
  DirectedGraph Reachable ReachablePlus ReachableAll AllReach NoneReaches
  rank_lt_of_reachablePlus acyclic_of_rank_lt not_reachable_of_rank_le closed_pred_of_reachable
  not_reachable_of_closed_pred hasEdge mem_of_hasEdge validPath reachable_of_path umt2NodeCount
  umt2EdgeCount umt2Meta umt2Rank umt2Mask isSFree isChenFree isDgkFree isZuckFree isQEFree
  isZipFree isU18Free isJ35Free isJ46Free isJFamily umt2Buckets umt2Edges umt2_rank_lt
  isJFamily_implies_isSFree_and_isQEFree umt2_dag_acyclic s_excluded_from_J qe_excluded_from_J
  s_isolation_theorems chen_dgk_zuck_qe_isolation key_dag_paths
)

end UMT2
