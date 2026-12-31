import Ku.Small
open Ku.Own
#eval let t := table 5; IO.println (repr ((List.range 6).map fun i => (at_ (t.2.2.2.getD 0 #[]) i).length))
