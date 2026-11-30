import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.SortTailSources
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.ValueIteration
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.IndexIteration
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7600000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices

def countAddress (z : Nat) (count : Int) :=
  readIndex 4096 256 z (integralMod (α := Unit) .int count 4294967296).toNat

theorem count_bound (z : Nat) (count : Int) : countAddress z count<1048576 :=
  address_bound z (integralMod (α := Unit) .int count 4294967296).toNat

structure TailReady {α : Type} (n : Nat) (rankNames : RankNames) (names : CutNames)
    (s : State α) (count : Values α .int [n]) : Prop where
  z : s.regs .nat [n] rankNames.z=some (fun i=>i.1.val)
  count : s.regs .int [n] names.count=some count

theorem value_tail_code (d : Scratch) : valueCutTail d=valueTailCode 1048576 d := rfl
theorem index_tail_code (d : Scratch) : indexCutTail d=indexTailCode 1048576 d := rfl

def storedRankValue {α : Type} {n : Nat} (M : Algebra α) (values : Clean α) (count : Values α .int [n])
    (i : Fin n) : α :=
  M.cast none .bf16 .bf16 (values ⟨countAddress i.val (count (i,PUnit.unit)),count_bound _ _⟩)

def valueTailRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (count : Values α .int [n]) (h : TailReady n valueRanks valueCuts s count) :
    {t : State α // run M (valueTailCode n d) s=some t} := by
  have hz := h.z
  have hc := h.count
  dsimp [valueRanks,valueCuts] at hz hc
  refine ⟨?_,?_⟩
  swap
  simp [valueTailCode,valueTailProgram,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hc]
  rfl

theorem valueTailSafe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (count : Values α .int [n]) (h : TailReady n valueRanks valueCuts s count)
    (b : RegionName→Nat) (read : 1048576≤b d.clean) (stored : n≤b d.sortedValue) :
    Safety.traceSafeList M b (valueTailCode n d) s := by
  have hz := h.z
  have hc := h.count
  dsimp [valueRanks,valueCuts] at hz hc
  simp [valueTailCode,valueTailProgram,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hc]
  constructor
  · intro i
    exact (count_bound i.val (count (i,PUnit.unit))).trans_le read
  · intro i
    exact i.isLt.trans_le stored

theorem valueTailCell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (count : Values α .int [n]) (h : TailReady n valueRanks valueCuts s count)
    (values : Clean α) (read : ∀ i : Fin 1048576, (s.mem d.clean i.val).read .bf16=values i)
    (i : Fin n) :
    (valueTailRun n M d s count h).val.mem d.sortedValue i.val=
      Cell.mk .bf16 (storedRankValue M values count i) := by
  simp only [valueTailRun]
  rw [dense_at n d.sortedValue _ _ i.val i.isLt]
  have get := read ⟨countAddress i.val (count (i,PUnit.unit)),count_bound _ _⟩
  simp only [countAddress,readIndex,integralMod] at get
  simp only [storedRankValue,countAddress,readIndex,ofFloat,toFloat,bop,Broadcast.leftIndex,
    Broadcast.rightIndex,integralMod,id_eq,get]

theorem valueTailFrame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (count : Values α .int [n]) (h : TailReady n valueRanks valueCuts s count)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ d.sortedValue) (n ≤ i)) :
    (valueTailRun n M d s count h).val.mem r i=s.mem r i := by
  simp only [valueTailRun]
  exact dense_frame n d.sortedValue _ _ r i outside

def indexTailRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (count : Values α .int [n]) (h : TailReady n indexRanks indexCuts s count) :
    {t : State α // run M (indexTailCode n d) s=some t} := by
  have hz := h.z
  have hc := h.count
  dsimp [indexRanks,indexCuts] at hz hc
  refine ⟨?_,?_⟩
  swap
  simp [indexTailCode,indexTailProgram,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hc]
  rfl

theorem indexTailSafe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (count : Values α .int [n]) (h : TailReady n indexRanks indexCuts s count)
    (b : RegionName→Nat) (stored : n≤b d.sortedIndex) :
    Safety.traceSafeList M b (indexTailCode n d) s := by
  have hz := h.z
  have hc := h.count
  dsimp [indexRanks,indexCuts] at hz hc
  simp [indexTailCode,indexTailProgram,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hc]
  intro i
  exact i.isLt.trans_le stored

theorem indexTailCell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (count : Values α .int [n]) (h : TailReady n indexRanks indexCuts s count) (i : Fin n) :
    (indexTailRun n M d s count h).val.mem d.sortedIndex i.val=Cell.mk .int (count (i,PUnit.unit)) := by
  simp only [indexTailRun]
  exact dense_at n d.sortedIndex _ _ i.val i.isLt

theorem indexTailFrame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (count : Values α .int [n]) (h : TailReady n indexRanks indexCuts s count)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ d.sortedIndex) (n ≤ i)) :
    (indexTailRun n M d s count h).val.mem r i=s.mem r i := by
  simp only [indexTailRun]
  exact dense_frame n d.sortedIndex _ _ r i outside

#axiomsClean valueTailSafe
#axiomsClean valueTailCell
#axiomsClean indexTailSafe
#axiomsClean indexTailCell
end
end VeriTile.Triton.FP.StableTopKScratch
