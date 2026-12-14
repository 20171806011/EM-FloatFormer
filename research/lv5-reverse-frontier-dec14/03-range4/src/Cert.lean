import Oracle

namespace RF4

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem checkBook0 : verifyBook (.one .a) = true := by decide +kernel
theorem checkBook1 : verifyBook (.one .b) = true := by decide +kernel
theorem checkBook2 : verifyBook (.one .c) = true := by decide +kernel
theorem checkBook3 : verifyBook (.one .d) = true := by decide +kernel
theorem checkBook4 : verifyBook (.two .a .b) = true := by decide +kernel
theorem checkBook5 : verifyBook (.two .a .c) = true := by decide +kernel
theorem checkBook6 : verifyBook (.two .a .d) = true := by decide +kernel
theorem checkBook7 : verifyBook (.two .b .c) = true := by decide +kernel
theorem checkBook8 : verifyBook (.two .b .d) = true := by decide +kernel
theorem checkBook9 : verifyBook (.two .c .d) = true := by decide +kernel
theorem checkBook10 : verifyBook (.three .a .b .c) = true := by decide +kernel
theorem checkBook11 : verifyBook (.three .a .b .d) = true := by decide +kernel
theorem checkBook12 : verifyBook (.three .a .c .d) = true := by decide +kernel
theorem checkBook13 : verifyBook (.three .b .c .d) = true := by decide +kernel
theorem checkBook14 : verifyBook (.all) = true := by decide +kernel
theorem checkSpecial : verifySpecial = true := by decide +kernel

theorem checkBooks {B : Book} (h : B ∈ books) : verifyBook B = true := by
  simp only [books, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkBook0
  · exact checkBook1
  · exact checkBook2
  · exact checkBook3
  · exact checkBook4
  · exact checkBook5
  · exact checkBook6
  · exact checkBook7
  · exact checkBook8
  · exact checkBook9
  · exact checkBook10
  · exact checkBook11
  · exact checkBook12
  · exact checkBook13
  · exact checkBook14

end RF4
