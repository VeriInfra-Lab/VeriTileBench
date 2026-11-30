import bench.bug_detection.tasks.moe__s16.Proofs.FP.Words
import bench.bug_detection.tasks.moe__s16.Proofs.FP.PrefixSource
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm (xWord singleWord tiny16 big16 read_word)
noncomputable section

structure SampleMemory (mem : RegionName → Nat → Cell Carrier) : Prop where
  token : ∀ i, mem "x" i = Cell.mk .bf16 (value16 (xWord i))
  router : ∀ i, mem "router" i = Cell.mk .bf16 (value16 zero16)
  gate : ∀ i, mem "gate" i = Cell.mk .bf16 (value16 (singleWord tiny16 i))
  up : ∀ i, mem "up" i = Cell.mk .bf16 (value16 (singleWord big16 i))
  down : ∀ i, mem "down" i = Cell.mk .bf16 (value16 (singleWord downWord i))
  sharedGate : ∀ i, mem "shared_gate" i = Cell.mk .bf16 (value16 zero16)
  sharedUp : ∀ i, mem "shared_up" i = Cell.mk .bf16 (value16 zero16)
  sharedDown : ∀ i, mem "shared_down" i = Cell.mk .bf16 (value16 zero16)

def inputRegions : List RegionName :=
  ["x","router","gate","up","down","shared_gate","shared_up","shared_down"]

theorem preserve_inputs (old new : RegionName → Nat → Cell Carrier) (sample : SampleMemory old)
    (frame : ∀ r i, r∈inputRegions → new r i=old r i) : SampleMemory new := by
  constructor <;> intro i
  · rw [frame "x" i (by decide), sample.token]
  · rw [frame "router" i (by decide), sample.router]
  · rw [frame "gate" i (by decide), sample.gate]
  · rw [frame "up" i (by decide), sample.up]
  · rw [frame "down" i (by decide), sample.down]
  · rw [frame "shared_gate" i (by decide), sample.sharedGate]
  · rw [frame "shared_up" i (by decide), sample.sharedUp]
  · rw [frame "shared_down" i (by decide), sample.sharedDown]

structure Axes (tokens : Nat) (s : State Carrier) : Prop where
  tokensAxis : s.regs .nat [tokens] "t" = some (fun i=>i.1.val)
  hidden : s.regs .nat [2048] "h" = some (fun i=>i.1.val)
  experts : s.regs .nat [128] "e" = some (fun i=>i.1.val)
  slots : s.regs .nat [6] "j" = some (fun i=>i.1.val)
  intermediate : s.regs .nat [640] "k" = some (fun i=>i.1.val)

def xValues (tokens : Nat) (mem : RegionName → Nat → Cell Carrier) : Values Carrier .bf16 [tokens,2048] :=
  fun i=>(mem "x" (i.1.val*2048+i.2.1.val)).read .bf16

def routerValues (mem : RegionName → Nat → Cell Carrier) : Values Carrier .bf16 [2048,128] :=
  fun i=>(mem "router" (i.2.1.val*2048+i.1.val)).read .bf16

theorem x_lane {tokens : Nat} (mem : RegionName → Nat → Cell Carrier) (sample : SampleMemory mem)
    (r : Fin tokens) (lane : Fin 2048) :
    xValues tokens mem (r,lane,PUnit.unit)=value16 (singleWord one16 lane.val) := by
  have k : (r.val*2048+lane.val)%2048=lane.val := by omega
  simp only [xValues,sample.token,read_word,xWord,singleWord,k]

theorem router_lane (mem : RegionName → Nat → Cell Carrier) (sample : SampleMemory mem)
    (i : TileIndex [2048,128]) : routerValues mem i=value16 zero16 := by
  simp only [routerValues,sample.router,read_word]

#axiomsClean x_lane
#axiomsClean router_lane
end
end VeriTile.Triton.FP.MoEPacked
