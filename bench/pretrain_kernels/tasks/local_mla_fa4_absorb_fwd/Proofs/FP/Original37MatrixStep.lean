import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Original37MatrixWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SingleLoop

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.KeyOutput
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 19000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

theorem matrixFrameOriginal37 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal37 rows cols s) (colsFit : cols≤2048) (rowsFit : rows≤256)
    (r : RegionName) (off : Nat) (outside : r≠"vmm_3" ∨ 524288≤off) :
    (workOriginal37 rest rows cols s  axes).val.mem r off=s.mem r off := by
  simp only [workOriginal37]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "vmm_3"
    (fun j=> j.1.val*2048+j.2.1.val) _ _ r off
    (outside.imp_right (fun age j _ => by
      have h1 := j.1.isLt
      have h2 := j.2.1.isLt
      change off ≠  j.1.val*2048+j.2.1.val
      omega)) _

attribute [local irreducible] prepareOriginal37 workOriginal37 in
private theorem executeWordsOriginal37At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (rows : Nat) (rowsFit : rows ≤ 256)
    (inputs : MemoryAs s "vto_copy_19" 131072 (fun _=>bf ScoreWitness.keyLatent))
    (weights : MemoryAs s "vto_copy_5" 1048576 (fun a=>bf (if a/512%256=0 ∧ a%512=0 then ScoreWitness.keyWeight else plus16)))
    (leftFit : 131072≤b "vto_copy_19") (rightFit : 1048576≤b "vto_copy_5")
    (resultFit : 524288≤b "vmm_3") :
    ∃ t, Trace (model rest) b (widthOriginal37 rows 2048).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"vmm_3" ∨ 524288≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "vmm_3" (rows * 2048) (fun a=>bf (headLane Bool.false (decide (a%256=0)))) := by
  let a := prepareOriginal37 rest rows 2048 s
  let valid := preparedOriginal37 rest rows 2048 s
  let t := workOriginal37 rest rows 2048 a.val  valid
  have first : Trace (model rest) b (startOriginal37 rows 2048) s a.val :=
    ⟨a.property,safePrepareOriginal37 rest rows 2048 s b⟩
  have middle : Trace (model rest) b (bodyOriginal37 rows 2048) a.val t.val :=
    ⟨t.property,safeWorkOriginal37 rest rows 2048 a.val  valid b
      rowsFit (Nat.le_refl _) leftFit rightFit resultFit⟩
  have same : a.val.mem=s.mem := by unfold a prepareOriginal37; rfl
  have newLeft : MemoryAs a.val "vto_copy_19" 131072 (fun _=>bf ScoreWitness.keyLatent) := by
    intro i inside
    rw [same]
    exact inputs i inside
  have newRight : MemoryAs a.val "vto_copy_5" 1048576 (fun a=>bf (if a/512%256=0 ∧ a%512=0 then ScoreWitness.keyWeight else plus16)) := by
    intro i inside
    rw [same]
    exact weights i inside
  refine ⟨t.val,?_,?_,?_⟩
  · rw [splitOriginal37]
    exact first.concat (middle)
  · intro r off other
    exact (matrixFrameOriginal37 rest rows 2048 a.val valid (Nat.le_refl _) rowsFit r off other).trans
      (congrFun (congrFun same r) off)
  · let v (col : Fin 2048) := bf (headLane Bool.false (decide (col.val%256=0)))
    have readback (i : TileIndex [rows,2048]) := wordsOriginal37 rest rows 2048 a.val  valid
          rowsFit (Nat.le_refl _) newLeft newRight i
    have flat := flattenWords (rows := rows) "vmm_3" t.val (by decide : 0<2048) v (by
      intro i
      simpa only [t,v] using readback i)
    intro off inside
    have observed := flat off inside
    dsimp only [v] at observed
    rw [show off%2048%256=off%256 by omega] at observed
    exact observed

theorem executeWordsOriginal37 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (inputs : MemoryAs s "vto_copy_19" 131072 (fun _=>bf ScoreWitness.keyLatent))
    (weights : MemoryAs s "vto_copy_5" 1048576 (fun a=>bf (if a/512%256=0 ∧ a%512=0 then ScoreWitness.keyWeight else plus16)))
    (leftFit : 131072≤b "vto_copy_19") (rightFit : 1048576≤b "vto_copy_5")
    (resultFit : 524288≤b "vmm_3") :
    ∃ t, Trace (model rest) b ((Kernels.original.surfaceBody.drop 195).take 8) s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"vmm_3" ∨ 524288≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) := by
  rw [← widthOriginal37_exact]
  exact executeWordsOriginal37At rest b s 256 (Nat.le_refl _) inputs weights leftFit rightFit resultFit

#axiomsClean matrixFrameOriginal37
#axiomsClean executeWordsOriginal37
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.KeyOutput
