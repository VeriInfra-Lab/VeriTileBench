import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Original28MatrixWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SingleLoop

namespace VeriTile.Triton.FP.NonAbsorbWideScore.AbsorbKeyProjection
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 19000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

theorem matrixFrameOriginal28 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal28 rows cols s) (colsFit : cols≤576) (rowsFit : rows≤256)
    (r : RegionName) (off : Nat) (outside : r≠"vmm_2" ∨ 147456≤off) :
    (workOriginal28 rest rows cols s  axes).val.mem r off=s.mem r off := by
  simp only [workOriginal28]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "vmm_2"
    (fun j=> j.1.val*576+j.2.1.val) _ _ r off
    (outside.imp_right (fun age j _ => by
      have h1 := j.1.isLt
      have h2 := j.2.1.isLt
      change off ≠  j.1.val*576+j.2.1.val
      omega)) _

attribute [local irreducible] prepareOriginal28 workOriginal28 in
theorem executeWordsOriginal28 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (inputs : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (weights : MemoryAs s "vto_copy_3" 294912 (fun a=>bf (initialLatent (decide (a/512<512 ∧ a%512=0)))))
    (leftFit : 131072≤b "input0") (rightFit : 294912≤b "vto_copy_3")
    (resultFit : 147456≤b "vmm_2") :
    ∃ t, Trace (model rest) b ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 146).take 8) s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"vmm_2" ∨ 147456≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "vmm_2" 147456 (fun a=>bf (initialLatent (decide (a%576<512)))) := by
  let a := prepareOriginal28 rest 256 576 s
  let valid := preparedOriginal28 rest 256 576 s
  let t := workOriginal28 rest 256 576 a.val  valid
  have first : Trace (model rest) b (startOriginal28 256 576) s a.val :=
    ⟨a.property,safePrepareOriginal28 rest 256 576 s b⟩
  have middle : Trace (model rest) b (bodyOriginal28 256 576) a.val t.val :=
    ⟨t.property,safeWorkOriginal28 rest 256 576 a.val  valid b
      (by decide) (by decide)  leftFit rightFit resultFit⟩
  have same : a.val.mem=s.mem := by unfold a prepareOriginal28; rfl
  have newLeft : MemoryAs a.val "input0" 131072 (fun a=>bf (tokens a)) := by
    intro i inside
    rw [same]
    exact inputs i inside
  have newRight : MemoryAs a.val "vto_copy_3" 294912 (fun a=>bf (initialLatent (decide (a/512<512 ∧ a%512=0)))) := by
    intro i inside
    rw [same]
    exact weights i inside
  refine ⟨t.val,?_,?_,?_⟩
  · rw [←widthOriginal28_exact,splitOriginal28]
    exact first.concat (middle)
  · intro r off other
    exact (matrixFrameOriginal28 rest 256 576 a.val valid (by decide) (by decide) r off other).trans
      (congrFun (congrFun same r) off)
  · let v (col : Fin 576) := bf (initialLatent (decide (col.val<512)))
    have readback (i : TileIndex [256,576]) := wordsOriginal28 rest 256 576 a.val  valid
          (by decide) (by decide) newLeft newRight i
    have flat := flattenWords "vmm_2" t.val (by decide : 0<576) v (by
      intro i
      simpa [t,v] using readback i)
    intro off inside
    have observed := flat off inside
    dsimp only [v] at observed

    exact observed

#axiomsClean matrixFrameOriginal28
#axiomsClean executeWordsOriginal28
end
end VeriTile.Triton.FP.NonAbsorbWideScore.AbsorbKeyProjection
