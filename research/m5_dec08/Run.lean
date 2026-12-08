import SCC
import Examples

open M5.SCC M5Dec08.Examples

/- Run the verified decision and extraction on actual integer columns. -/
#eval oneBitTest (List.finRange 5) start 1
#eval oneBitTest (List.finRange 5) start 2
#eval (solve (List.finRange 5) start 1).map fun p =>
  ((M5.OneBit.action p.1.1 false, M5.OneBit.action p.1.1 true),
   (M5.OneBit.action p.1.2 false, M5.OneBit.action p.1.2 true),
   (List.finRange 5).map p.2)
#eval (solve (List.finRange 5) start 2).isSome
