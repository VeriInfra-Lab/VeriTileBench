import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate50MatrixWords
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

theorem matrixFrameCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate50 rows cols s) (colsFit : cols≤1024) (rowsFit : rows≤256)
    (r : RegionName) (off : Nat) (outside : r≠"candidate_vbmm_1" ∨ 262144≤off) :
    (workCandidate50 rest rows cols s 0 axes).val.mem r off=s.mem r off := by
  simp only [workCandidate50]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vbmm_1"
    (fun j=>0*262144+ j.1.val*1024+j.2.1.val) _ _ r off
    (outside.imp_right (fun age j _ => by
      have h1 := j.1.isLt
      have h2 := j.2.1.isLt
      change off ≠ 0*262144+ j.1.val*1024+j.2.1.val
      omega)) _

attribute [local irreducible] prepareCandidate50 workCandidate50 in
private theorem executeWordsCandidate50At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (rows : Nat) (rowsFit : rows ≤ 256)
    (inputs : MemoryAs s "candidate_vto_copy_19" 65536 (fun a=>bf one16))
    (weights : MemoryAs s "candidate_vto_copy_5" 524288 (fun a=>bf (if a/256%256=0 ∧ a%256=0 then keyWord else plus16)))
    (leftFit : 65536≤b "candidate_vto_copy_19") (rightFit : 524288≤b "candidate_vto_copy_5")
    (resultFit : 262144≤b "candidate_vbmm_1") :
    ∃ t, Trace (model rest) b (widthCandidate50 rows 1024).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_1" ∨ 262144≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vbmm_1" (rows * 1024) (fun a=>bf plus16) := by
  let a := prepareCandidate50 rest rows 1024 s
  let valid := preparedCandidate50 rest rows 1024 s
  let t := workCandidate50 rest rows 1024 a.val 0 valid
  have first : Trace (model rest) b (startCandidate50 rows 1024) s a.val :=
    ⟨a.property,safePrepareCandidate50 rest rows 1024 s b⟩
  have middle : Trace (model rest) b (bodyCandidate50 rows 1024) (a.val.setReg "r50_group" .nat [] (fun _=>0)) t.val :=
    ⟨t.property,safeWorkCandidate50 rest rows 1024 a.val 0 valid b
      rowsFit (Nat.le_refl _) (by decide) leftFit rightFit resultFit⟩
  have same : a.val.mem=s.mem := by unfold a prepareCandidate50; rfl
  have newLeft : MemoryAs a.val "candidate_vto_copy_19" 65536 (fun a=>bf one16) := by
    intro i inside
    rw [same]
    exact inputs i inside
  have newRight : MemoryAs a.val "candidate_vto_copy_5" 524288 (fun a=>bf (if a/256%256=0 ∧ a%256=0 then keyWord else plus16)) := by
    intro i inside
    rw [same]
    exact weights i inside
  refine ⟨t.val,?_,?_,?_⟩
  · rw [splitCandidate50]
    exact first.concat (single_loop (model rest) b "r50_group" _ _ _ middle)
  · intro r off other
    exact (matrixFrameCandidate50 rest rows 1024 a.val valid (Nat.le_refl _) rowsFit r off other).trans
      (congrFun (congrFun same r) off)
  · let v (col : Fin 1024) := bf (headLane Bool.false (decide False))
    have readback (i : TileIndex [rows,1024]) := wordsCandidate50 rest rows 1024 a.val 0 valid
          rowsFit (Nat.le_refl _) newLeft newRight i
    have flat := flattenWords (rows := rows) "candidate_vbmm_1" t.val (by decide : 0<1024) v (by
      intro i
      have observed := readback i
      rw [Nat.zero_mul, Nat.zero_add] at observed
      exact observed)
    intro off inside
    have observed := flat off inside
    dsimp only [v] at observed

    exact observed

theorem executeWordsCandidate50 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (inputs : MemoryAs s "candidate_vto_copy_19" 65536 (fun a=>bf one16))
    (weights : MemoryAs s "candidate_vto_copy_5" 524288 (fun a=>bf (if a/256%256=0 ∧ a%256=0 then keyWord else plus16)))
    (leftFit : 65536≤b "candidate_vto_copy_19") (rightFit : 524288≤b "candidate_vto_copy_5")
    (resultFit : 262144≤b "candidate_vbmm_1") :
    ∃ t, Trace (model rest) b candidate50.surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm_1" ∨ 262144≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vbmm_1" 262144 (fun a=>bf plus16) := by
  rw [←widthCandidate50_exact]
  exact executeWordsCandidate50At rest b s 256 (Nat.le_refl _) inputs weights leftFit rightFit resultFit

#axiomsClean matrixFrameCandidate50
#axiomsClean executeWordsCandidate50
end
end VeriTile.Triton.FP.NonAbsorbWideScore
