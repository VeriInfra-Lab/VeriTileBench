import bench.bug_detection.tasks.mlp_gelu_exact_vs_tanh.Kernels
import bench.bug_detection.tasks.mlp_gelu_exact_vs_tanh.Proofs.FP.Model

namespace VeriTile.Triton.FP.GeluComparison
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.mlp_gelu_exact_vs_tanh
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 13000
set_option maxHeartbeats 5300000

def source (candidate : Bool) := if candidate then Kernels.candidate else Kernels.original
def program (candidate : Bool) := (source candidate).surfaceBody
def setupCode := (program Bool.false).take 3
def loadCode := ((program Bool.false).drop 3).take 3
def dotCode := ((program Bool.false).drop 6).take 2
def gateCode (candidate : Bool) := ((program candidate).drop 8).take 3
def downLoadCode := ((program Bool.false).drop 11).take 1
def outCode := (program Bool.false).drop 12

theorem source_code (candidate : Bool) :
    program candidate=setupCode++(loadCode++(dotCode++(gateCode candidate++(downLoadCode++outCode)))) := by
  cases candidate <;> rfl

structure Axes (s : State Carrier) : Prop where
  row : s.regs .nat [16] "r"=some (fun i=>i.1.val)
  hidden : s.regs .nat [2048] "h"=some (fun i=>i.1.val)
  col : s.regs .nat [1024] "j"=some (fun i=>i.1.val)

structure Bounds (b : RegionName → Nat) : Prop where
  input : 32768≤b "x"
  gate : 2097152≤b "gate"
  up : 2097152≤b "up"
  down : 2097152≤b "down"
  output : 32768≤b "out"

def inputTile (mem : RegionName → Nat → Cell Carrier) : Values Carrier .bf16 [16,2048] :=
  fun i=>(mem "x" (i.1.val*2048+i.2.1.val)).read .bf16

def firstWeight (mem : RegionName → Nat → Cell Carrier) (r : RegionName) :
    Values Carrier .bf16 [2048,1024] :=
  fun i=>(mem r (i.2.1.val*2048+i.1.val)).read .bf16

def downWeight (mem : RegionName → Nat → Cell Carrier) : Values Carrier .bf16 [1024,2048] :=
  fun i=>(mem "down" (i.2.1.val*1024+i.1.val)).read .bf16

theorem append_run {M : Algebra Carrier} {a b : List ComputeStmt} {s t u : State Carrier}
    (first : run M a s=some t) (last : run M b t=some u) : run M (a++b) s=some u := by
  rw [run_append,first]
  exact last

theorem append_safe {M : Algebra Carrier} {b : RegionName → Nat} {a c : List ComputeStmt} {s t : State Carrier}
    (ran : run M a s=some t) (first : Safety.traceSafeList M b a s) (last : Safety.traceSafeList M b c t) :
    Safety.traceSafeList M b (a++c) s := by
  rw [Safety.traceSafeList_append]
  refine ⟨first,?_⟩
  intro r yes
  exact (Option.some.inj (yes.symm.trans ran)).symm ▸ last

end
end VeriTile.Triton.FP.GeluComparison
