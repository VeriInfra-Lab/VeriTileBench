import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate49MatrixWords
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

theorem matrixFrameCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate49 rows cols s) (colsFit : cols≤1024) (rowsFit : rows≤256)
    (r : RegionName) (off : Nat) (outside : r≠"candidate_vbmm" ∨ 262144≤off) :
    (workCandidate49 rest rows cols s 0 axes).val.mem r off=s.mem r off := by
  simp only [workCandidate49]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vbmm"
    (fun j=>0*262144+ j.1.val*1024+j.2.1.val) _ _ r off
    (outside.imp_right (fun age j _ => by
      have h1 := j.1.isLt
      have h2 := j.2.1.isLt
      change off ≠ 0*262144+ j.1.val*1024+j.2.1.val
      omega)) _

attribute [local irreducible] prepareCandidate49 workCandidate49 in
private theorem executeWordsCandidate49At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (rows : Nat) (rowsFit : rows ≤ 256)
    (inputs : MemoryAs s "candidate_vto_copy_19" 65536 (fun a=>bf one16))
    (weights : MemoryAs s "candidate_vto_copy_5" 524288 (fun a=>bf (if a/256%256=0 ∧ a%256=0 then keyWord else plus16)))
    (leftFit : 65536≤b "candidate_vto_copy_19") (rightFit : 524288≤b "candidate_vto_copy_5")
    (resultFit : 262144≤b "candidate_vbmm") :
    ∃ t, Trace (model rest) b (widthCandidate49 rows 1024).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm" ∨ 262144≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vbmm" (rows * 1024) (fun a=>bf (headLane Bool.false (decide (a%128=0)))) := by
  let a := prepareCandidate49 rest rows 1024 s
  let valid := preparedCandidate49 rest rows 1024 s
  let t := workCandidate49 rest rows 1024 a.val 0 valid
  have first : Trace (model rest) b (startCandidate49 rows 1024) s a.val :=
    ⟨a.property,safePrepareCandidate49 rest rows 1024 s b⟩
  have middle : Trace (model rest) b (bodyCandidate49 rows 1024) (a.val.setReg "r49_group" .nat [] (fun _=>0)) t.val :=
    ⟨t.property,safeWorkCandidate49 rest rows 1024 a.val 0 valid b
      rowsFit (Nat.le_refl _) (by decide) leftFit rightFit resultFit⟩
  have same : a.val.mem=s.mem := by unfold a prepareCandidate49; rfl
  have newLeft : MemoryAs a.val "candidate_vto_copy_19" 65536 (fun a=>bf one16) := by
    intro i inside
    rw [same]
    exact inputs i inside
  have newRight : MemoryAs a.val "candidate_vto_copy_5" 524288 (fun a=>bf (if a/256%256=0 ∧ a%256=0 then keyWord else plus16)) := by
    intro i inside
    rw [same]
    exact weights i inside
  refine ⟨t.val,?_,?_,?_⟩
  · rw [splitCandidate49]
    exact first.concat (single_loop (model rest) b "r49_group" _ _ _ middle)
  · intro r off other
    exact (matrixFrameCandidate49 rest rows 1024 a.val valid (Nat.le_refl _) rowsFit r off other).trans
      (congrFun (congrFun same r) off)
  · let v (col : Fin 1024) := bf (headLane Bool.false (decide (col.val%128=0)))
    have readback (i : TileIndex [rows,1024]) := wordsCandidate49 rest rows 1024 a.val 0 valid
          rowsFit (Nat.le_refl _) newLeft newRight i
    have flat := flattenWords (rows := rows) "candidate_vbmm" t.val (by decide : 0<1024) v (by
      intro i
      have observed := readback i
      rw [Nat.zero_mul, Nat.zero_add] at observed
      exact observed)
    intro off inside
    have observed := flat off inside
    dsimp only [v] at observed
    rw [show off%1024%128=off%128 by omega] at observed
    exact observed

theorem executeWordsCandidate49 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (inputs : MemoryAs s "candidate_vto_copy_19" 65536 (fun a=>bf one16))
    (weights : MemoryAs s "candidate_vto_copy_5" 524288 (fun a=>bf (if a/256%256=0 ∧ a%256=0 then keyWord else plus16)))
    (leftFit : 65536≤b "candidate_vto_copy_19") (rightFit : 524288≤b "candidate_vto_copy_5")
    (resultFit : 262144≤b "candidate_vbmm") :
    ∃ t, Trace (model rest) b candidate49.surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r≠"candidate_vbmm" ∨ 262144≤off → t.mem r off=s.mem r off) ∧
      MemoryAs t "candidate_vbmm" 262144 (fun a=>bf (headLane Bool.false (decide (a%128=0)))) := by
  rw [←widthCandidate49_exact]
  exact executeWordsCandidate49At rest b s 256 (Nat.le_refl _) inputs weights leftFit rightFit resultFit

#axiomsClean matrixFrameCandidate49
#axiomsClean executeWordsCandidate49
end
end VeriTile.Triton.FP.NonAbsorbWideScore
