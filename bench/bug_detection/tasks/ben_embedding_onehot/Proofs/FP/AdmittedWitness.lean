import bench.bug_detection.StrictScalarRuleDomain
import bench.examples.StableLogSumExp.Proofs.UnconditionalModel
import bench.bug_detection.tasks.ben_embedding_onehot.IO
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Bench.BugDetection.ben_embedding_onehot.AdmittedWitness
open VeriTile Triton FP.Structural
open scoped VeriTile.Spec
open SourceGraph (zero32 one32 nan32 best best_zero originalSource candidateSource)
open Examples.StableLogSumExpUnconditional.Model (Number)
open VeriTile.Bench.BugDetection.Shared
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

/-- Store a BF16 word as its exact widening in the FP32 carrier. The cell
itself keeps its BF16 tag. Casting to BF16 explicitly rounds before widening. -/
def bf16 (x : Number) : Number := FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue x)

def maxima (d : FloatDType) {sh : TileShape} (ax : Fin sh.length)
    (v : Values Number d.toTileDType sh) :
    Option (Values Number d.toTileDType (TileShape.eraseAxis sh ax) ×
      Values Number .nat (TileShape.eraseAxis sh ax)) :=
  if hn : 0 < TileShape.axisDim sh ax then
    let idx := fun i => best hn (fun k => toFloat d (v (TileShape.insertAxisIndex sh ax i k)))
    some (fun i => v (TileShape.insertAxisIndex sh ax i (idx i)), fun i => (idx i).val)
  else none

def scalar : Algebra Number := FP.Software.strictFP32
  { Examples.StableLogSumExpUnconditional.Model.rest with
    cast := fun _ _ dst x => if dst = .bf16 then bf16 x else x
    indexedMax := fun _ d {_} ax v => maxima d ax v }

/-- The BF16 dot uses left-to-right FP32 products and sums. The outer
strictFP32 adapter keeps this dot and the stable first-maximum implementation. -/
def machine : Algebra Number := FP.Software.strictFP32 (ColumnLocalDot.model scalar)

/-- The FP32 words for 2^24 and 1 belong to the fixed finite guard.
Exact rounded addition at (2^24, 1, 1) violates admitted ADD-ASSOC. -/
theorem machine_excludes_admission (R : FP.ScalarArithmetic.Rules) :
    ¬ ScalarRuleDomain.Models R.assumptions machine :=
  ScalarRuleDomain.strictFP32_excludes_admission (ColumnLocalDot.model scalar) R

theorem indexed (p : Option ComputeDType) (d : FloatDType) {sh : TileShape} (ax : Fin sh.length)
    (v : Values Number d.toTileDType sh) : machine.indexedMax p d ax v = maxima d ax v := rfl

theorem dot (p : Option ComputeDType) {m k n : Nat}
    (a : Values Number .bf16 [m,k]) (b : Values Number .bf16 [k,n]) :
    machine.dotTyped p .bf16 .bf16 .fp32 {} (batch := []) a b =
      some (ColumnLocalDot.values scalar (some .fp32) .bf16 .bf16 .fp32 [] a b) :=
  ColumnLocalDot.supported scalar p (batch := []) (m := m) (k := k) (n := n) a b

private theorem bf16_zero : bf16 zero32 = zero32 :=
  (congrArg (FP.cast .fp32 .ieeeValue) SourceGraph.narrow_zero).trans SourceGraph.widen_zero
private theorem bf16_one : bf16 one32 = one32 :=
  (congrArg (FP.cast .fp32 .ieeeValue) SourceGraph.narrow_one).trans SourceGraph.widen_one
private theorem bf16_nan : bf16 nan32 = nan32 :=
  (congrArg (FP.cast .fp32 .ieeeValue) SourceGraph.narrow_nan).trans SourceGraph.widen_nan

theorem bf16_output_words :
    (FP.cast .bf16 .ieeeValue one32).bits.toNat = 0x3f80 ∧
    (FP.cast .bf16 .ieeeValue nan32).bits.toNat = 0x7fc0 := by
  rw [SourceGraph.narrow_one, SourceGraph.narrow_nan]
  decide +kernel

/-- Row-major addresses of weight[0,0] and weight[1,0] are 0 and 2048. -/
def weight (k : Nat) : Number := if k = 0 then one32 else if k = 2048 then nan32 else zero32

def vals : (IO.FP.io Number).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))
  · exact fun _ => zero32
  · exact fun j => weight j.1.val

def start : State Number where
  mem := fun r k => .mk .bf16 (if r = "weight" then weight k else zero32)
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun d _ _ => defaultValue d

theorem bounded : (IO.FP.io Number).InBounds SourceGraph.witnessBounds vals :=
  SourceGraph.witness_in_bounds

theorem inputs : (IO.FP.io Number).InputCells vals start := by
  intro i j _
  fin_cases i
  · rfl
  · change TileIndex [2097152] at j
    change Cell.mk .bf16 (weight (TileShape.linearIndex [2097152] j)) = Cell.mk .bf16 (weight j.1.val)
    simp [TileShape.linearIndex, TileShape.product]

private theorem scalar_zero : scalar.literal (some .fp32) .fp32 0 = zero32 := by
  simp [scalar, FP.Software.strictFP32, FP.Software.scalarFP32, FP.Software.fp32Context]

private theorem dot_cast (x : Number) : scalar.cast (some .fp32) .bf16 .fp32 x = x := rfl
private theorem dot_add (x y : Number) :
    scalar.binary (some .fp32) .fp32 .add x y = FP.add .ieeeValue x y := rfl
private theorem dot_mul (x y : Number) :
    scalar.binary (some .fp32) .fp32 .mul x y = FP.mul .ieeeValue x y := rfl

private theorem dot_lane {m n tail : Nat} (a : Values Number .bf16 [m,tail+2])
    (b : Values Number .bf16 [tail+2,n]) (r : Fin m) (c : Fin n)
    (ha : ∀ k, a (r,k,PUnit.unit) = if k.val = 0 then one32 else zero32)
    (hb : ∀ k, b (k,c,PUnit.unit) = if k.val = 0 then one32 else if k.val = 1 then nan32 else zero32) :
    ColumnLocalDot.values scalar (some .fp32) .bf16 .bf16 .fp32 [] a b (r,c,PUnit.unit) = nan32 := by
  let step := fun (s : Number) (k : Fin (tail+2)) => FP.add .ieeeValue s
    (FP.mul .ieeeValue (if k.val = 0 then one32 else zero32)
      (if k.val = 0 then one32 else if k.val = 1 then nan32 else zero32))
  simp only [ColumnLocalDot.values, ofFloat, toFloat, ha, hb, scalar_zero, dot_cast, dot_add, dot_mul]
  change (List.finRange (tail+2)).foldl step zero32 = nan32
  have absorb (xs : List (Fin (tail+2))) : xs.foldl step nan32 = nan32 := by
    induction xs with
    | nil => rfl
    | cons k xs ih => simpa only [List.foldl_cons, step, SourceGraph.add_nan] using ih
  rw [@List.finRange_succ (tail+1), @List.finRange_succ tail, List.map_cons,
    List.foldl_cons, List.foldl_cons]
  have first : step zero32 0 = one32 := by
    simp [step, SourceGraph.mul_one_one, SourceGraph.add_zero_one]
  have second : step one32 (Fin.succ (0 : Fin (tail+1))) = nan32 := by
    simp [step, SourceGraph.mul_zero_nan, SourceGraph.add_one_nan]
  rw [first, second]
  exact absorb _

def originalExecution (n : Nat) (initial : State Number) :
    {final : State Number // run machine (originalSource n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [originalSource,ComputeKernel.surfaceBody,run,step,evalExpr,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,indexed,
    maxima,TileShape.axisDim]
  rfl

abbrev Product := {m k n : Nat} → Values Number .bf16 [m,k] → Values Number .bf16 [k,n] →
  Values Number .fp32 [m,n]

def orderedProduct : Product := fun {_ _ _} a b =>
  ColumnLocalDot.values scalar (some .fp32) .bf16 .bf16 .fp32 [] a b

abbrev Implements (product : Product) := ∀ (p : Option ComputeDType) {m k n : Nat}
  (a : Values Number .bf16 [m,k]) (b : Values Number .bf16 [k,n]),
  machine.dotTyped p .bf16 .bf16 .fp32 {} (batch := []) a b = some (product a b)

theorem ordered : Implements @orderedProduct := fun p {_ _ _} a b => dot p a b

def candidateExecution (product : Product) (hd : Implements @product) (n : Nat) (initial : State Number) :
    {final : State Number // run machine (candidateSource n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidateSource,ComputeKernel.surfaceBody,run,step,evalExpr,evalOp_unfold,
    State.setReg,numeric,numericEq,bop,store,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,indexed,
    maxima,TileShape.axisDim,hd]
  rfl

def argIndex (n : Nat) (initial : State Number) (row : Fin n) : Fin 1024 :=
  best (by decide) (fun k => machine.cast (some .fp32) .bf16 .real
    (Cell.read .bf16 (initial.mem "x" (row.val*1024+k.val))))

def indicator (n : Nat) (initial : State Number) : Values Number .bf16 [n,1024] :=
  fun (row,k,_) => machine.cast none .real .bf16
    (if k.val=(argIndex n initial row).val
      then machine.literal (some .fp32) .real 1 else machine.literal (some .fp32) .real 0)

def weights (initial : State Number) : Values Number .bf16 [1024,2048] :=
  fun (k,col,_) => Cell.read .bf16 (initial.mem "weight" (k.val*2048+col.val))

theorem original_at_zero (n : Nat) (positive : 0<n) (initial : State Number) :
    (originalExecution n initial).val.mem "out" 0 = Cell.mk .bf16
      (Cell.read .bf16 (initial.mem "weight" ((argIndex n initial ⟨0,positive⟩).val*2048))) := by
  simp only [originalExecution]
  rw [FP.DenseTile.matrix_at_explicit n 2048 "out" _ _ 0 (by omega)]
  simp only [FP.DenseTile.matrixIndex,argIndex,TileShape.insertAxisIndex,ofFloat,toFloat,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  rfl

theorem candidate_at_zero (product : Product) (hd : Implements @product) (n : Nat)
    (positive : 0 < n) (initial : State Number) :
    (candidateExecution @product hd n initial).val.mem "out" 0 = Cell.mk .bf16
      (machine.cast none .fp32 .bf16
        (product (indicator n initial) (weights initial)
          ((⟨0,positive⟩ : Fin n),(⟨0,by decide⟩ : Fin 2048),PUnit.unit))) := by
  simp only [candidateExecution]
  rw [FP.DenseTile.matrix_at_explicit n 2048 "out" _ _ 0 (by omega)]
  simp only [FP.DenseTile.matrixIndex,TileShape.insertAxisIndex,ofFloat,toFloat,
    Nat.zero_div,Nat.zero_mod]
  simp only [id_eq, show (1.0 : ℝ)=1 by norm_num, show (0.0 : ℝ)=0 by norm_num]
  conv_rhs => unfold indicator weights argIndex

private theorem chosen (n : Nat) (row : Fin n) : (argIndex n start row).val = 0 := by
  apply best_zero
  intro k
  rfl

private theorem machine_one : machine.literal (some .fp32) .real 1 = one32 := by
  simp [machine, FP.Software.strictFP32, FP.Software.scalarFP32, FP.Software.fp32Context,
    SourceGraph.one32, FP.ScalarOpsLaws.one]
  decide +kernel

private theorem machine_zero : machine.literal (some .fp32) .real 0 = zero32 := by
  simp [machine, FP.Software.strictFP32, FP.Software.scalarFP32, FP.Software.fp32Context]

private theorem narrow (d : FloatDType) (x : Number) : machine.cast none d .bf16 x = bf16 x := by
  cases d <;> rfl

private theorem hot (n : Nat) (row : Fin n) (k : Fin 1024) :
    indicator n start (row,k,PUnit.unit) = if k.val=0 then one32 else zero32 := by
  simp only [indicator, chosen]
  split_ifs <;> simp only [machine_one, machine_zero, narrow, bf16_one, bf16_zero]

private theorem column (k : Fin 1024) : weights start (k,0,PUnit.unit) =
    if k.val=0 then one32 else if k.val=1 then nan32 else zero32 := by
  change weight (k.val*2048+0) = _
  simp only [Nat.add_zero, weight, show k.val*2048=0 ↔ k.val=0 by omega,
    show k.val*2048=2048 ↔ k.val=1 by omega]

def job (kernel : ComputeKernel) : Invocation Number :=
  { kernel, backend := machine, pids := fun _ => 0 }

/-- Both launches run from identical typed memory and write different BF16
words at the first output coordinate. -/
theorem outputs :
    ∃ left right,
      runSchedule [job Kernels.original] start = some left ∧
      runSchedule [job Kernels.candidate] start = some right ∧
      left.mem "out" 0 = Cell.mk .bf16 one32 ∧ right.mem "out" 0 = Cell.mk .bf16 nan32 := by
  refine ⟨(originalExecution 64 start).val, (candidateExecution @orderedProduct ordered 64 start).val, ?_, ?_, ?_, ?_⟩
  · rw [runSchedule_singleton]
    exact (originalExecution 64 start).property
  · rw [runSchedule_singleton]
    exact (candidateExecution @orderedProduct ordered 64 start).property
  · rw [original_at_zero 64 (by decide) start, chosen]
    rfl
  · rw [candidate_at_zero @orderedProduct ordered 64 (by decide) start]
    unfold orderedProduct
    have hn := dot_lane (tail := 1022) (indicator 64 start) (weights start)
      (⟨0, by decide⟩ : Fin 64) (⟨0, by decide⟩ : Fin 2048) (hot 64 _) column
    rw [hn, narrow, bf16_nan]

theorem distinct : Cell.mk .bf16 (α := Number) one32 ≠ Cell.mk .bf16 nan32 := by
  intro same
  have bits := congrArg (fun c : Cell Number => (Cell.read .bf16 c).bits.toNat) same
  exact (by decide +kernel : one32.bits.toNat ≠ nan32.bits.toNat) bits

#axiomsClean machine_excludes_admission
#axiomsClean outputs

theorem original_safe (n : Nat) (bounded : n ≤ 64)
    (bounds : RegionName → Nat) (hx : 65536 ≤ bounds "x") (hw : 2097152 ≤ bounds "weight")
    (ho : n*2048 ≤ bounds "out") (initial : State Number) :
    Safety.traceSafeList machine bounds (originalSource n).surfaceBody initial := by
  simp [originalSource,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,evalExpr,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,indexed,maxima,TileShape.axisDim]
  try simp only [Safety.safeOp.eq_def]
  try simp
  refine ⟨?_,?_,?_⟩
  · intro row k
    change row.val*1024+k.val < bounds "x"
    have hr := row.isLt
    have hk := k.isLt
    omega
  · intro row col
    change (argIndex n initial row).val*2048+col.val < bounds "weight"
    have selected := (argIndex n initial row).isLt
    have hc := col.isLt
    omega
  · intro row col
    change row.val*2048+col.val < bounds "out"
    have hr := row.isLt
    have hc := col.isLt
    omega

theorem candidate_safe (n : Nat) (bounded : n ≤ 64)
    (bounds : RegionName → Nat) (hx : 65536 ≤ bounds "x") (hw : 2097152 ≤ bounds "weight")
    (ho : n*2048 ≤ bounds "out") (initial : State Number) :
    Safety.traceSafeList machine bounds (candidateSource n).surfaceBody initial := by
  simp [candidateSource,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,evalExpr,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,indexed,maxima,TileShape.axisDim,dot]
  try simp only [Safety.safeOp.eq_def]
  try simp [numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  refine ⟨?_,?_,?_⟩
  · intro row k
    change row.val*1024+k.val < bounds "x"
    have hr := row.isLt
    have hk := k.isLt
    omega
  · intro k col
    change k.val*2048+col.val < bounds "weight"
    have hk := k.isLt
    have hc := col.isLt
    omega
  · intro row col
    change row.val*2048+col.val < bounds "out"
    have hr := row.isLt
    have hc := col.isLt
    omega


theorem safe : ScheduleSafe SourceGraph.witnessBounds [job Kernels.original] start ∧
    ScheduleSafe SourceGraph.witnessBounds [job Kernels.candidate] start := by
  have hx : 65536 ≤ SourceGraph.witnessBounds "x" := by decide
  have hw : 2097152 ≤ SourceGraph.witnessBounds "weight" := by decide
  have ho : 64*2048 ≤ SourceGraph.witnessBounds "out" := by decide
  constructor <;> rw [scheduleSafe_singleton]
  · exact original_safe 64 (by decide) _ hx hw ho _
  · exact candidate_safe 64 (by decide) _ hx hw ho _

#axiomsClean safe

/-- Strict equality of these two concrete launches would equate their first
active BF16 output cells. -/
theorem refutes {allowed : (SourceGraph.io Number).Inputs → Prop}
    (p q : ProgramIO.GuardedProgram (SourceGraph.io Number) allowed (ScalarRuleDomain.domain machine))
    (legal : allowed vals) (leftJobs : p.jobs = [job Kernels.original])
    (rightJobs : q.jobs = [job Kernels.candidate]) : ¬ Spec.Equiv p q [] := by
  intro equiv
  obtain ⟨left, right, hl, hr, leftCell, rightCell⟩ := outputs
  have obs := SourceGraph.Observation.of_equiv p q [] equiv vals legal
    SourceGraph.witnessBounds bounded start inputs
  simp only [SourceGraph.Observation.observe, leftJobs, rightJobs, hl, hr] at obs
  have lane := congrFun (congrFun (Option.some.inj obs) (⟨0, by decide⟩ : Fin 1))
    ((⟨0, by decide⟩ : Fin 131072), PUnit.unit)
  simp only [SourceGraph.io, if_pos trivial] at lane
  change some (mapCell id (left.mem "out" 0)) = some (mapCell id (right.mem "out" 0)) at lane
  rw [leftCell, rightCell] at lane
  exact distinct (Option.some.inj lane)

#axiomsClean refutes

end
end VeriTile.Bench.BugDetection.ben_embedding_onehot.AdmittedWitness
