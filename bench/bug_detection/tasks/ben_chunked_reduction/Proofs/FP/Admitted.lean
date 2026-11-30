import bench.bug_detection.tasks.ben_chunked_reduction.Proofs.FP.ChunkPlan
import bench.bug_detection.tasks.ben_chunked_reduction.Proofs.FP.Safety
import bench.bug_detection.tasks.ben_chunked_reduction.IO
import VeriTile.Triton.Float.InputBindingIO

namespace VeriTile.Bench.BugDetection.ben_chunked_reduction
open VeriTile Triton FP.Structural FP.Equational
open FP.ChunkedReduction

namespace Admitted
noncomputable section
variable {α : Type} [Inhabited α]
set_option maxRecDepth 14000
set_option maxHeartbeats 3500000

/-- A single source invocation on a shared BF16/FP32 execution backend. The only
variable part is its source. Both sides use the same primitive model and
the same shape/axis-indexed family of FP32 reduction schedules. -/
structure Program where
  kernel : ComputeKernel

def Program.job (p : Program) (M : Algebra α) (plans : Schedules) : Invocation α :=
  { kernel := p.kernel, backend := FP.ScalarReduction.algebra M plans, pids := fun _ => 0 }

/-- Every carrier and backend must validate the selected rules on its supplied domain. Check their
finite operands along both reduction trees, including intermediate sums.
The conclusion covers safety, successful runs, typed memory and the frame
outside the task's output. -/
def ExecutionUnder (rules : Spec.Assumptions FP.GuardedFragment) (p q : Program) : Prop :=
  ∀ (α : Type) [Inhabited α] (M : Algebra α) (D : FP.Guarded.Domain α), FP.Guarded.Models rules M D →
    ∀ (plans : Schedules) (vals : (IO.FP.io α).Inputs), IO.FP.admissible vals →
    ∀ bounds, (IO.FP.io α).InBounds bounds vals → ∀ s, (IO.FP.io α).InputCells vals s →
    ChunkPlan.FiniteOperands M D plans s →
    let left := p.job M plans
    let right := q.job M plans
    left.Safe bounds s ∧ right.Safe bounds s ∧
      ∃ a b, left.run s = some a ∧ right.run s = some b ∧ a.mem = b.mem ∧
        (IO.FP.io α).Frame vals s a ∧ (IO.FP.io α).Frame vals s b

/-- A numerical step compares the two executions under the admitted rules. -/
def Equivalent (rules : Spec.Assumptions FP.GuardedFragment) (p q : Program) : Prop :=
  ExecutionUnder rules p q

instance : Spec.ProgramSyntax Program where
  Statement := FP.GuardedFragment
  theory := FP.Guarded.fp32Theory
  Signature := List TileDType
  signature _ := [.bf16]
  body p := [⟨[], p.kernel.surfaceBody, .real, none⟩]
  sameContext := Eq
  structural := some (fun _ _ => False)
  numerical := Equivalent

omit [Inhabited α] in
private theorem bounds_of_io (vals : (IO.FP.io α).Inputs) (bounds : RegionName → Nat)
    (h : (IO.FP.io α).InBounds bounds vals) :
    32768 ≤ bounds "x" ∧ 2048 ≤ bounds "weight" ∧ 32768 ≤ bounds "out" := by
  exact ⟨h.2.1 (0 : Fin 2) ((32767 : Fin 32768),PUnit.unit) trivial,
    h.2.1 (1 : Fin 2) ((2047 : Fin 2048),PUnit.unit) trivial,
    h.2.2.1 (0 : Fin 1) ((32767 : Fin 32768),PUnit.unit) trivial⟩

open rmsnorm_w_fp16_roundtrip.SourceGraph (offset)
open rmsnorm_w_fp16_roundtrip.SourceGraph.Generic (execution execution_mem)

omit [Inhabited α] in
private theorem outside_output (vals : (IO.FP.io α).Inputs) (r : RegionName) (a : Nat)
    (outside : (IO.FP.io α).Outside vals r a) :
    r ≠ "out" ∨ ∀ i : TileIndex [16,2048], a ≠ offset i := by
  by_cases hr : r = "out"
  · right
    subst r
    intro i
    let j : Fin 32768 := ⟨offset i, rmsnorm_w_fp16_roundtrip.SourceGraph.matrix_bound i.1 i.2.1⟩
    have hout := (outside.1 (0 : Fin 1) (j,PUnit.unit) trivial).resolve_left (fun h => h rfl)
    change a ≠ TileShape.linearIndex [32768] (j,PUnit.unit) at hout
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using hout
  · exact Or.inl hr

omit [Inhabited α] in
private theorem stores_congr {ι : Type} (xs : List ι) (dst : ι → Nat)
    (a b : ι → α) (s t : State α) (values : a = b) (memory : s.mem = t.mem) :
    (xs.foldl (fun st i => st.write "out" (dst i) (.mk .bf16 (a i))) s).mem =
    (xs.foldl (fun st i => st.write "out" (dst i) (.mk .bf16 (b i))) t).mem := by
  simp only [FP.SiluExpansion.scatter_memory, values, memory]

/-- Keep the tile dimensions symbolic while composing the two source traces.
Their final stores use identical addresses and the common RMS suffix. -/
private theorem executions {rows width piece pieces : Nat} (B : Algebra α)
    (divisor : ℝ) (sameWidth : divisor = (width : ℝ)) (start : State α)
    (totals : rmsnorm_w_fp16_roundtrip.SourceGraph.Generic.sumSquares B rows width start =
      candidateTotals B rows width piece pieces start) :
    ∃ a b : State α,
      run B (rmsnorm_w_fp16_roundtrip.SourceGraph.source Bool.false rows width divisor).surfaceBody start = some a ∧
      run B (candidateSource rows width piece pieces).surfaceBody start = some b ∧
      a.mem = b.mem ∧
      ∀ (r : RegionName) (addr : Nat), (r ≠ "out" ∨ ∀ i : TileIndex [rows,width], addr ≠ offset i) →
        a.mem r addr = start.mem r addr := by
  let left := execution B Bool.false rows width divisor start
  let right := candidateExecution B rows width piece pieces start
  refine ⟨left.val, right.val, left.property, right.property, ?_⟩
  have outputs : rmsnorm_w_fp16_roundtrip.SourceGraph.Generic.result B Bool.false rows width divisor start =
      FP.ChunkedReduction.result B rows width width start (candidateTotals B rows width piece pieces start) := by
    unfold rmsnorm_w_fp16_roundtrip.SourceGraph.Generic.result rmsnorm_w_fp16_roundtrip.SourceGraph.Generic.normalized
    rw [totals, sameWidth]
    rfl
  let loop := loopFromSetup B rows width piece pieces start
  have lm := execution_mem B Bool.false rows width divisor start
  have rm := finish_mem B rows width piece pieces start loop.val
    (candidateTotals B rows width piece pieces start) loop.property.2
  change right.val.mem = _ at rm
  refine ⟨lm.trans ((stores_congr (TileShape.allIndices [rows,width]) offset _ _
    start loop.val outputs loop.property.2.mem.symm).trans rm.symm), ?_⟩
  intro r addr outside
  apply (congrFun (congrFun lm r) addr).trans
  apply State.scatter_frame
  exact outside.imp_right (fun h i _ => h i)


theorem execution_under_rules (R : FP.ScalarArithmetic.Rules) :
    ExecutionUnder R.assumptions ⟨Kernels.original⟩ ⟨Kernels.candidate⟩ := by
  intro α _ M D models plans vals _ bounds backed initial _ finite
  let B := FP.ScalarReduction.algebra M plans
  let start := (Program.job ⟨Kernels.original⟩ M plans).initial initial
  obtain ⟨hx,hw,ho⟩ := bounds_of_io vals bounds backed
  have totals := ChunkPlan.totals_equal R M D models plans start finite
  obtain ⟨left, right, lr, rr, both, lm⟩ :=
    executions (rows := 16) (width := 2048) (piece := 256) (pieces := 8) B 2048.0 (by norm_num) start totals
  have leftFrame : (IO.FP.io α).Frame vals initial left :=
    fun r a outside => lm r a (outside_output vals r a outside)
  exact ⟨rmsnorm_w_fp16_roundtrip.SourceGraph.Generic.safe B Bool.false 16 2048 2048.0 bounds hx hw ho start,
    candidate_safe B 16 bounds hx hw ho start, left, right, lr, rr, both, leftFrame,
    fun r a outside => (congrFun (congrFun both r) a).symm.trans (leftFrame r a outside)⟩

#axiomsClean execution_under_rules
end
end Admitted
end VeriTile.Bench.BugDetection.ben_chunked_reduction
