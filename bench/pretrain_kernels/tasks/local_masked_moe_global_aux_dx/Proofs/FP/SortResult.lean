import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.SortCut
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.SortResult

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.SortExecution

open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Triton.FP.MaskedSeqAuxBackward.Sort
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames readIndex)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def publishValueRun (stem : String) {α : Type} [Inhabited α] (M : Algebra α) (d : Regions) (s : State α)
    (count : Values α .int [512]) (h : TailReady 512 (rankRegisters stem) (cutRegisters stem) s count) :
    {t : State α // run M (publishValuesCode stem d) s=some t} := by
  have hz := h.z
  have hc := h.count
  dsimp [rankRegisters,cutRegisters] at hz hc
  refine ⟨?_,?_⟩
  swap
  simp [publishValuesCode,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,reg_eq_iff,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hc]
  rfl

theorem publish_value_safe (stem : String) {α : Type} [Inhabited α] (M : Algebra α) (d : Regions) (s : State α)
    (count : Values α .int [512]) (h : TailReady 512 (rankRegisters stem) (cutRegisters stem) s count)
    (b : RegionName→Nat) (read : 512≤b d.clean) (stored : 512≤b d.value) :
    Safety.traceSafeList M b (publishValuesCode stem d) s := by
  have hz := h.z
  have hc := h.count
  dsimp [rankRegisters,cutRegisters] at hz hc
  simp [publishValuesCode,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,reg_eq_iff,numeric,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hc]
  constructor
  · intro i
    exact (count_bound i.val (count (i,PUnit.unit))).trans_le read
  · intro i
    exact i.isLt.trans_le stored

theorem publish_value_cell (stem : String) {α : Type} [Inhabited α] (M : Algebra α) (d : Regions) (s : State α)
    (count : Values α .int [512]) (h : TailReady 512 (rankRegisters stem) (cutRegisters stem) s count)
    (values : Clean α) (read : ∀ i : Fin 512, (s.mem d.clean i.val).read .real=values i)
    (i : Fin 512) :
    (publishValueRun stem M d s count h).val.mem d.value i.val=
      Cell.mk .real (storedRankValue M values count i) := by
  simp only [publishValueRun]
  rw [dense_at 512 d.value _ _ i.val i.isLt]
  have get := read ⟨countAddress i.val (count (i,PUnit.unit)),count_bound _ _⟩
  simp only [countAddress,readIndex,integralMod] at get
  simp only [storedRankValue,countAddress,readIndex,ofFloat,toFloat,bop,Broadcast.leftIndex,
    Broadcast.rightIndex,integralMod,id_eq,get]

theorem publish_value_frame (stem : String) {α : Type} [Inhabited α] (M : Algebra α) (d : Regions) (s : State α)
    (count : Values α .int [512]) (h : TailReady 512 (rankRegisters stem) (cutRegisters stem) s count)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ d.value) (512 ≤ i)) :
    (publishValueRun stem M d s count h).val.mem r i=s.mem r i := by
  simp only [publishValueRun]
  exact dense_frame 512 d.value _ _ r i outside

def publishIndexRun (stem : String) {α : Type} [Inhabited α] (M : Algebra α) (d : Regions) (s : State α)
    (count : Values α .int [512]) (h : TailReady 512 (rankRegisters stem) (cutRegisters stem) s count) :
    {t : State α // run M (publishIndicesCode stem d) s=some t} := by
  have hz := h.z
  have hc := h.count
  dsimp [rankRegisters,cutRegisters] at hz hc
  refine ⟨?_,?_⟩
  swap
  simp [publishIndicesCode,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,reg_eq_iff,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hc]
  rfl

theorem publish_index_safe (stem : String) {α : Type} [Inhabited α] (M : Algebra α) (d : Regions) (s : State α)
    (count : Values α .int [512]) (h : TailReady 512 (rankRegisters stem) (cutRegisters stem) s count)
    (b : RegionName→Nat) (stored : 512≤b d.index) :
    Safety.traceSafeList M b (publishIndicesCode stem d) s := by
  have hz := h.z
  have hc := h.count
  dsimp [rankRegisters,cutRegisters] at hz hc
  simp [publishIndicesCode,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,reg_eq_iff,numeric,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hc]
  intro i
  exact i.isLt.trans_le stored

theorem publish_index_cell (stem : String) {α : Type} [Inhabited α] (M : Algebra α) (d : Regions) (s : State α)
    (count : Values α .int [512]) (h : TailReady 512 (rankRegisters stem) (cutRegisters stem) s count) (i : Fin 512) :
    (publishIndexRun stem M d s count h).val.mem d.index i.val=Cell.mk .int (count (i,PUnit.unit)) := by
  simp only [publishIndexRun]
  exact dense_at 512 d.index _ _ i.val i.isLt

theorem publish_index_frame (stem : String) {α : Type} [Inhabited α] (M : Algebra α) (d : Regions) (s : State α)
    (count : Values α .int [512]) (h : TailReady 512 (rankRegisters stem) (cutRegisters stem) s count)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ d.index) (512 ≤ i)) :
    (publishIndexRun stem M d s count h).val.mem r i=s.mem r i := by
  simp only [publishIndexRun]
  exact dense_frame 512 d.index _ _ r i outside

#axiomsClean publish_value_safe
#axiomsClean publish_value_cell
#axiomsClean publish_index_safe
#axiomsClean publish_index_cell

theorem publishValues (stem : String) {α : Type} [Inhabited α] (M : Algebra α) (d : Regions)
    (s : State α) (counts : Values α .int [512]) (loaded : TailReady 512 (rankRegisters stem) (cutRegisters stem) s counts)
    (b : RegionName→Nat) (hread : 512≤b d.clean) (hwrite : 512≤b d.value)
    (data : Clean α) (read : ∀ i : Fin 512, (s.mem d.clean i.val).read .real=data i) :
    ∃ t, Trace M b (publishValuesCode stem d) s t ∧ Frames [(d.value,512)] s t ∧
      ∀ i : Fin 512, t.mem d.value i.val=Cell.mk .real (storedRankValue M data counts i) := by
  let endState := publishValueRun stem M d s counts loaded
  refine ⟨endState.val,⟨endState.property,publish_value_safe stem M d s counts loaded b hread hwrite⟩,?_,
    publish_value_cell stem M d s counts loaded data read⟩
  intro r i outside
  exact publish_value_frame stem M d s counts loaded r i (outside (d.value,512) (by simp))

theorem publishIndices (stem : String) {α : Type} [Inhabited α] (M : Algebra α) (d : Regions)
    (s : State α) (counts : Values α .int [512]) (loaded : TailReady 512 (rankRegisters stem) (cutRegisters stem) s counts)
    (b : RegionName→Nat) (hwrite : 512≤b d.index) :
    ∃ t, Trace M b (publishIndicesCode stem d) s t ∧ Frames [(d.index,512)] s t ∧
      ∀ i : Fin 512, t.mem d.index i.val=Cell.mk .int (counts (i,PUnit.unit)) := by
  let endState := publishIndexRun stem M d s counts loaded
  refine ⟨endState.val,⟨endState.property,publish_index_safe stem M d s counts loaded b hwrite⟩,?_,
    publish_index_cell stem M d s counts loaded⟩
  intro r i outside
  exact publish_index_frame stem M d s counts loaded r i (outside (d.index,512) (by simp))

#axiomsClean publishValues
#axiomsClean publishIndices

theorem executeSortValues (stem : String) {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Regions) (b : RegionName→Nat) (access : SortBounds d b) (s : State α) (data : Clean α)
    (cells : ∀ i : Fin 512, (s.mem d.clean i.val).read .real=data i) :
    ∃ t, Trace (rankModel rest eq lt) b (valueCode stem d) s t ∧
      Frames [(d.value,512)] s t ∧
      ∀ i : Fin 512, t.mem d.value i.val=
        Cell.mk .real (storedRankValue (rankModel rest eq lt) data (sortedCount eq lt data) i) := by
  let M := rankModel rest eq lt
  obtain ⟨mid,ran,ready,mem⟩ := executeCut stem rest eq lt d s b access.clean data cells
  have h : TailReady 512 (rankRegisters stem) (cutRegisters stem) mid (sortedCount eq lt data) := ⟨ready.z,ready.count⟩

  have normalized : ∀ i : Fin 512, (mid.mem d.clean i.val).read .real=data i := by
    intro i
    rw [mem]
    exact cells i
  obtain ⟨t,published,frame,words⟩ :=
    publishValues stem M d mid (sortedCount eq lt data) h b access.clean access.values data normalized
  refine ⟨t,?_,?_,words⟩
  · rw [valueCode]
    exact ran.concat published
  · intro r i outside
    exact (frame r i outside).trans (congrFun (congrFun mem r) i)

#axiomsClean executeSortValues

theorem executeSortIndices (stem : String) {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Regions) (b : RegionName→Nat) (access : SortBounds d b) (s : State α) (data : Clean α)
    (cells : ∀ i : Fin 512, (s.mem d.clean i.val).read .real=data i) :
    ∃ t, Trace (rankModel rest eq lt) b (indexCode stem d) s t ∧
      Frames [(d.index,512)] s t ∧
      ∀ i : Fin 512, t.mem d.index i.val=
        Cell.mk .int (sortedCount eq lt data (i,PUnit.unit)) := by
  let M := rankModel rest eq lt
  obtain ⟨mid,ran,ready,mem⟩ := executeCut stem rest eq lt d s b access.clean data cells
  have h : TailReady 512 (rankRegisters stem) (cutRegisters stem) mid (sortedCount eq lt data) := ⟨ready.z,ready.count⟩

  obtain ⟨t,published,frame,words⟩ :=
    publishIndices stem M d mid (sortedCount eq lt data) h b access.indices
  refine ⟨t,?_,?_,words⟩
  · rw [indexCode]
    exact ran.concat published
  · intro r i outside
    exact (frame r i outside).trans (congrFun (congrFun mem r) i)

#axiomsClean executeSortIndices

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.SortExecution
