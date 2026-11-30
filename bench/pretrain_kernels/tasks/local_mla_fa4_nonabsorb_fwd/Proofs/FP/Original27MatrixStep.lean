import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original27MatrixWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SingleLoop

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 19000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

theorem matrixFrameOriginal27 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal27 rows cols s) (colsFit : cols≤1536) (rowsFit : rows≤256)
    (r : RegionName) (off : Nat) (outside : r≠"vmm_1" ∨ 393216≤off) :
    (workOriginal27 rest rows cols s  axes).val.mem r off=s.mem r off := by
  simp only [workOriginal27]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "vmm_1"
    (fun j=> j.1.val*1536+j.2.1.val) _ _ r off
    (outside.imp_right (fun age j _ => by
      have h1 := j.1.isLt
      have h2 := j.2.1.isLt
      change off ≠  j.1.val*1536+j.2.1.val
      omega)) _

attribute [local irreducible] prepareOriginal27 workOriginal27 in
theorem executeWordsOriginal27 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (inputs : MemoryAs s "vto_copy_17" 65536 (fun a=>bf one16))
    (weights : MemoryAs s "vto_copy_2" 393216 (fun a=>bf (if a/256%192=0 ∧ a%256=0 then queryWord else plus16)))
    (leftFit : 65536≤b "vto_copy_17") (rightFit : 393216≤b "vto_copy_2")
    (resultFit : 393216≤b "vmm_1") :
    ∃ t, Trace (model rest) b original27.surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"vmm_1" ∨ 393216≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) := by
  let a := prepareOriginal27 rest 256 1536 s
  let valid := preparedOriginal27 rest 256 1536 s
  let t := workOriginal27 rest 256 1536 a.val  valid
  have first : Trace (model rest) b (startOriginal27 256 1536) s a.val :=
    ⟨a.property,safePrepareOriginal27 rest 256 1536 s b⟩
  have middle : Trace (model rest) b (bodyOriginal27 256 1536) a.val t.val :=
    ⟨t.property,safeWorkOriginal27 rest 256 1536 a.val  valid b
      (by decide) (by decide)  leftFit rightFit resultFit⟩
  have same : a.val.mem=s.mem := by unfold a prepareOriginal27; rfl
  have newLeft : MemoryAs a.val "vto_copy_17" 65536 (fun a=>bf one16) := by
    intro i inside
    rw [same]
    exact inputs i inside
  have newRight : MemoryAs a.val "vto_copy_2" 393216 (fun a=>bf (if a/256%192=0 ∧ a%256=0 then queryWord else plus16)) := by
    intro i inside
    rw [same]
    exact weights i inside
  refine ⟨t.val,?_,?_,?_⟩
  · rw [←widthOriginal27_exact,splitOriginal27]
    exact first.concat (middle)
  · intro r off other
    exact (matrixFrameOriginal27 rest 256 1536 a.val valid (by decide) (by decide) r off other).trans
      (congrFun (congrFun same r) off)
  · let v (col : Fin 1536) := bf (headLane Bool.true (decide (col.val%192=0)))
    have readback (i : TileIndex [256,1536]) := wordsOriginal27 rest 256 1536 a.val  valid
          (by decide) (by decide) newLeft newRight i
    have flat := flattenWords "vmm_1" t.val (by decide : 0<1536) v (by
      intro i
      simpa [t,v] using readback i)
    intro off inside
    have observed := flat off inside
    dsimp only [v] at observed
    rw [show off%1536%192=off%192 by omega] at observed
    exact observed

#axiomsClean matrixFrameOriginal27
#axiomsClean executeWordsOriginal27
end
end VeriTile.Triton.FP.NonAbsorbWideScore
