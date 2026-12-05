"""Read only CSI members from a local RAR with libarchive; never extract paths."""
import ctypes as c
import re
from ctypes.util import find_library
from pathlib import PurePosixPath
l=c.CDLL(find_library("archive"))
p=c.c_void_p
for name, res, argv in [
 ("read_new",p,[]),("read_support_filter_all",c.c_int,[p]),("read_support_format_all",c.c_int,[p]),
 ("read_open_filename",c.c_int,[p,c.c_char_p,c.c_size_t]),("read_next_header",c.c_int,[p,c.POINTER(p)]),
 ("entry_pathname",c.c_char_p,[p]),("entry_size",c.c_longlong,[p]),("read_data",c.c_ssize_t,[p,p,c.c_size_t]),
 ("read_data_skip",c.c_int,[p]),("read_free",c.c_int,[p]),("error_string",c.c_char_p,[p])]:
 f=getattr(l,"archive_"+name); f.restype=res; f.argtypes=argv

def members(path):
 a=l.archive_read_new()
 def check(code):
  if code<0: raise RuntimeError(l.archive_error_string(a))
 e=p()
 try:
  check(l.archive_read_support_filter_all(a))
  check(l.archive_read_support_format_all(a))
  check(l.archive_read_open_filename(a,str(path).encode(),32768))
  while (code:=l.archive_read_next_header(a,c.byref(e)))!=1:
   check(code)
   name=PurePosixPath(l.archive_entry_pathname(e).decode("utf-8",errors="replace"))
   size=l.archive_entry_size(e)
   if re.fullmatch(r"csi_a[0-9]+_[0-9]+(?:\.dat)?",name.name) and 0<size<=8_000_000:
    buf=c.create_string_buffer(size)
    got=l.archive_read_data(a,buf,size)
    check(got)
    if got!=size: raise ValueError("short member")
    yield str(name),buf.raw
   else:
    check(l.archive_read_data_skip(a))
 finally:
  l.archive_read_free(a)
