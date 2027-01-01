import Ku.EventFInductionAll
import Ku.EventMineApart
import Ku.EventEachCursor
import Ku.EventGoneReplay
import Ku.EventNicheOpen
import Ku.EventScopeCall
import Ku.EventShapeMakeExtended
import Ku.FAllMore
import Ku.FAimMore
import Ku.FBeginMore
import Ku.FCallMore
import Ku.FChangeMore
import Ku.FDefMore
import Ku.FEndsMore
import Ku.FOpenMore
import Ku.FPutMore
import Ku.FSmallMore
import Ku.FSwapMore
import Ku.FTagMore
/-! # What F asks for, and who gives it

Import this file to work on G, H or I: it brings `f_scoped_right`, the sites of all 23 events, and the lemmas made for filling them.

`f_scoped_right` has two hypotheses: `FLocalContracts B pr`, and the entry of the program. Here is every predicate that the
fields of `FLocalContracts` speak of, by who has to show it. `FContractsCheck.lean` walks the fields
and does not build if one is in no list, or if a list names one that no field speaks of: the lists cannot go out of date. What each says, in which
sites it stands and which lemmas already give it: `verify/found/f-contracts-ja.md`.

Left out of the lists are the equations of a site (`hf`, `he`, `hw`, `hj`, ...: which event, which function, what the judge
computes there) and its `Ok`s (the judge has no complaint up to there). They come from the run and from `Judge.check`. -/
namespace Ku.Event.Revised.Contracts
open Lean (Name)

/-- What F itself is about: no one owes these, they are the shape of the invariant and of the sites. -/
def shape : List Name := [``AtCore, ``Live, ``LiveBase, ``LiveMaskedCore, ``More, ``Grown, ``ArenaAt, ``ArenasOk,
  ``FLocalContracts, ``EventSites, ``EndSites, ``ControlSites, ``ScopedBoundary.Names, ``defOrdinary, ``MorePlace, ``PutNotBareVar]

/-- The words of `Cover.lean` and `Mean.lean` that the above are said in: what a fact, a loan and a value mean. -/
def words : List Name := [``Num.Holds, ``Cover.Cov, ``Cover.Settled, ``Cover.Und, ``Cover.EnvT, ``Cover.OfNode, ``Cover.Call.outs, ``Cover.numOf,
  ``Cover.Fine, ``Cover.GlobT, ``Cover.Fits, ``Cover.Tab, ``Cover.TypCore, ``Cover.Said, ``Cover.Fit_, ``Cover.Flag, ``Cover.Mark',
  ``Cover.Asked, ``Cover.Is, ``Cover.Counts, ``Cover.Lies, ``Cover.Call.firm, ``Cover.From, ``Cover.Over, ``Cover.Way, ``Cover.Found',
  ``Cover.Here, ``Cover.Mem, ``Cover.Ok, ``Cover.Tells, ``Cover.AskT, ``Cover.Call.hot, ``Cover.Typed, ``Cover.Val', ``Cover.Of, ``Cover.Still,
  ``Cover.Ext, ``Cover.Seen, ``Theorems.Inv.Pre, ``Theorems.Inv.Post, ``Theorems.Inv.does]

/-- G, a call: what the one called does to the memory of its caller, what is given back, what cleaning up runs,
and what is true of a call where it is entered. -/
def g : List Name := [``ScopedBoundary.entry, ``ScopedBoundary.also, ``Steady, ``Quiet, ``ScopedBoundary.KeepsCall, ``ScopedBoundary.KeepsClean,
  ``ScopedCallCoreRule, ``CallFrameRule, ``Called, ``ApartEntry, ``ArgsLiveRules,
  ``CoreCleanRule, ``PendingCoreCleanRule, ``PutCarryCleanCore, ``DropCoreRule, ``EmptyVarsRule,
  ``RetCoreCleanRule, ``RetCoreFrameRule, ``SwapOldCodes, ``SwapGatherReady,
  ``Cover.Apart, ``Cover.Rely, ``Cover.EntryPast, ``Cover.Lone, ``Cover.There, ``Cover.Firm]

/-- H, marks and arenas: `Aside` and where no node is of the arena that is written over. -/
def h : List Name := [``Cover.Aside, ``HandMoveRule, ``MaskMoveRule, ``NoArenaAt, ``NoLiveArenaAt,
  ``AssignDeadRule, ``AssignMarksRule, ``AssignAfterContracts, ``ExistingSlot, ``BaseExistingSlot,
  ``SwapGhostRule, ``SwapCoreMarkRule, ``SwapRenameCoreRule, ``ArenaCoreResetRule]

/-- I, the table of facts and the checks on the program alone: which fact is at which event, along which edge, and what
the types and the numbers say. -/
def i : List Name := [``MaskEdgeFacts, ``DeadEdges, ``CoreGuardRule, ``CoreSelectedRule, ``TagSelectedCoreRule,
  ``ReadType, ``WhoReady, ``ScalarReady, ``ScalarDefSource, ``CheckNumbers, ``UsedNumbers, ``SizeRules, ``EndLocal, ``EndRules,
  ``PartsOk, ``DeadCorePartsRules, ``DeadCorePartRule, ``FindReady, ``IdxReady, ``Cover.okIdx, ``FillFree, ``NoVarOuts, ``DeepRule,
  ``RootUsable, ``RootNoWriteBack, ``OpenStartReady, ``OpenKnownRead, ``OpenCopyMetaReady, ``NumOpenCoreRules,
  ``Theorems.there, ``Cover.ThereCoreFor, ``Cover.NumTy, ``Cover.NumPlaces, ``Cover.Free, ``Cover.Off]

/-- The sides of one event, put together of the above. -/
def sides : List Name := [``PutWholeSide, ``PutCaptureCoreSide, ``PutLastCoreSide, ``PutOrdinaryRootCoreSide, ``PutElemCoreSide, ``PutArenaRootCoreSide, ``FillNestedCoreSide,
  ``SwapOtherCoreSide, ``SwapWholeCoreSide, ``RetHandRule]

end Ku.Event.Revised.Contracts
