import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original18MatrixWords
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

theorem matrixFrameOriginal18 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal18 rows cols s) (colsFit : cols≤256) (rowsFit : rows≤256)
    (r : RegionName) (off : Nat) (outside : r≠"vmm" ∨ 65536≤off) :
    (workOriginal18 rest rows cols s  axes).val.mem r off=s.mem r off := by
  simp only [workOriginal18]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "vmm"
    (fun j=> j.1.val*256+j.2.1.val) _ _ r off
    (outside.imp_right (fun age j _ => by
      have h1 := j.1.isLt
      have h2 := j.2.1.isLt
      change off ≠  j.1.val*256+j.2.1.val
      omega)) _

attribute [local irreducible] prepareOriginal18 workOriginal18 in
theorem executeWordsOriginal18 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (inputs : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (weights : MemoryAs s "vto_copy" 131072 (fun a=>bf (initialLatent (decide (a%512=0)))))
    (leftFit : 131072≤b "input0") (rightFit : 131072≤b "vto_copy")
    (resultFit : 65536≤b "vmm") :
    ∃ t, Trace (model rest) b original18.surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"vmm" ∨ 65536≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "vmm" 65536 (fun a=>bf sixteen16) := by
  let a := prepareOriginal18 rest 256 256 s
  let valid := preparedOriginal18 rest 256 256 s
  let t := workOriginal18 rest 256 256 a.val  valid
  have first : Trace (model rest) b (startOriginal18 256 256) s a.val :=
    ⟨a.property,safePrepareOriginal18 rest 256 256 s b⟩
  have middle : Trace (model rest) b (bodyOriginal18 256 256) a.val t.val :=
    ⟨t.property,safeWorkOriginal18 rest 256 256 a.val  valid b
      (by decide) (by decide)  leftFit rightFit resultFit⟩
  have same : a.val.mem=s.mem := by unfold a prepareOriginal18; rfl
  have newLeft : MemoryAs a.val "input0" 131072 (fun a=>bf (tokens a)) := by
    intro i inside
    rw [same]
    exact inputs i inside
  have newRight : MemoryAs a.val "vto_copy" 131072 (fun a=>bf (initialLatent (decide (a%512=0)))) := by
    intro i inside
    rw [same]
    exact weights i inside
  refine ⟨t.val,?_,?_,?_⟩
  · rw [←widthOriginal18_exact,splitOriginal18]
    exact first.concat (middle)
  · intro r off other
    exact (matrixFrameOriginal18 rest 256 256 a.val valid (by decide) (by decide) r off other).trans
      (congrFun (congrFun same r) off)
  · let v (col : Fin 256) := bf (initialLatent (decide True))
    have readback (i : TileIndex [256,256]) := wordsOriginal18 rest 256 256 a.val  valid
          (by decide) (by decide) newLeft newRight i
    have flat := flattenWords "vmm" t.val (by decide : 0<256) v (by
      intro i
      simpa [t,v] using readback i)
    intro off inside
    have observed := flat off inside
    dsimp only [v] at observed

    exact observed

#axiomsClean matrixFrameOriginal18
#axiomsClean executeWordsOriginal18
end
end VeriTile.Triton.FP.NonAbsorbWideScore
