import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateKeyMatrixWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SingleLoop

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateMatrix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 19000000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

theorem matrixFrameCandidate49 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate49 rows cols s) (colsFit : cols≤1536) (rowsFit : rows≤128)
    (r : RegionName) (off : Nat) (outside : r≠"candidate_vbmm" ∨ 196608≤off) :
    (workCandidate49 rest rows cols s 0 axes).val.mem r off=s.mem r off := by
  simp only [workCandidate49]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vbmm"
    (fun j=>0*196608+ j.1.val*1536+j.2.1.val) _ _ r off
    (outside.imp_right (fun age j _ => by
      have h1 := j.1.isLt
      have h2 := j.2.1.isLt
      change off ≠ 0*196608+ j.1.val*1536+j.2.1.val
      omega)) _

#axiomsClean matrixFrameCandidate49

private theorem prepareCandidate49_mem (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    (prepareCandidate49 rest rows cols s).val.mem = s.mem := rfl

#axiomsClean matrixFrameCandidate49
#axiomsClean prepareCandidate49_mem

private def candidateKeyCoreProjectionResult (rest : Algebra Word) (rows cols : Nat) (s : State Word) : State Word :=
  (workCandidate49 rest rows cols (prepareCandidate49 rest rows cols s).val 0
    (preparedCandidate49 rest rows cols s)).val

attribute [local irreducible] prepareCandidate49 workCandidate49 in
private theorem candidateKeyCoreProjection_trace (rest : Algebra Word) (rows cols : Nat)
    (b : RegionName → Nat) (s : State Word) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 1536)
    (leftFit : 32768 ≤ b "candidate_vto_copy_21") (rightFit : 917504 ≤ b "candidate_vto_copy_5")
    (resultFit : 196608 ≤ b "candidate_vbmm") :
    Trace (model rest) b (widthCandidate49 rows cols).surfaceBody s
      (candidateKeyCoreProjectionResult rest rows cols s) := by
  let initial := prepareCandidate49 rest rows cols s
  let ready := preparedCandidate49 rest rows cols s
  let work := workCandidate49 rest rows cols initial.val 0 ready
  have first : Trace (model rest) b (startCandidate49 rows cols) s initial.val :=
    ⟨initial.property, safePrepareCandidate49 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyCandidate49 rows cols)
      (initial.val.setReg "r62_group" .nat [] (fun _ => 0)) work.val :=
    ⟨work.property, safeWorkCandidate49 rest rows cols initial.val 0 ready b
      rowsFit colsFit (by decide) leftFit rightFit resultFit⟩
  rw [splitCandidate49]
  exact first.concat (single_loop (model rest) b "r62_group" _ _ _ last)

#axiomsClean candidateKeyCoreProjection_trace

attribute [local irreducible] prepareCandidate49 workCandidate49 in
private theorem candidateKeyCoreProjection_frame (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (rowsFit : rows ≤ 128) (colsFit : cols ≤ 1536) (r : RegionName) (off : Nat)
    (outside : r ≠ "candidate_vbmm" ∨ 196608 ≤ off) :
    (candidateKeyCoreProjectionResult rest rows cols s).mem r off = s.mem r off := by
  let initial : State Word := (prepareCandidate49 rest rows cols s).val
  let axes : AxesCandidate49 rows cols initial := preparedCandidate49 rest rows cols s
  let final : State Word := (workCandidate49 rest rows cols initial 0 axes).val
  change final.mem r off = s.mem r off
  have kept : final.mem r off = initial.mem r off :=
    matrixFrameCandidate49 rest rows cols initial axes colsFit rowsFit r off outside
  have before : initial.mem r off = s.mem r off :=
    congrArg (fun mem : RegionName → Nat → Cell Word => mem r off)
      (prepareCandidate49_mem rest rows cols s)
  exact kept.trans before

#axiomsClean candidateKeyCoreProjection_frame

attribute [local irreducible] prepareCandidate49 workCandidate49 in
private theorem candidateKeyCoreProjection_words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (rowsFit : rows ≤ 128)
    (inputs : MemoryAs s "candidate_vto_copy_21" 32768 (fun _ => bf one16))
    (weights : MemoryAs s "candidate_vto_copy_5" 917504
      (fun a => bf (if a / 256 % 448 = 0 ∧ a % 256 = 0 then keyWord else plus16))) :
    MemoryAs (candidateKeyCoreProjectionResult rest rows 1536 s) "candidate_vbmm" (rows * 1536)
      (fun a => bf (headLane Bool.false (decide (a % 192 = 0)))) := by
  let initial : State Word := (prepareCandidate49 rest rows 1536 s).val
  have mem : initial.mem = s.mem := prepareCandidate49_mem rest rows 1536 s
  have newLeft : MemoryAs initial "candidate_vto_copy_21" 32768 (fun _ => bf one16) := by
    intro i inside
    rw [mem]
    exact inputs i inside
  have newRight : MemoryAs initial "candidate_vto_copy_5" 917504
      (fun a => bf (if a / 256 % 448 = 0 ∧ a % 256 = 0 then keyWord else plus16)) := by
    intro i inside
    rw [mem]
    exact weights i inside
  let v (col : Fin 1536) := bf (headLane Bool.false (decide (col.val % 192 = 0)))
  have readback (i : TileIndex [rows, 1536]) :
      (candidateKeyCoreProjectionResult rest rows 1536 s).mem "candidate_vbmm" (i.1.val * 1536 + i.2.1.val) =
        v i.2.1 := by
    have written := wordsCandidate49 rest rows 1536 initial 0 (preparedCandidate49 rest rows 1536 s)
      rowsFit (Nat.le_refl _) newLeft newRight i
    simpa only [candidateKeyCoreProjectionResult, Nat.zero_mul, Nat.zero_add, v] using written
  have flat := flattenWords (rows := rows) (width := 1536) "candidate_vbmm"
    (candidateKeyCoreProjectionResult rest rows 1536 s) (by decide) v readback
  intro off inside
  have observed := flat off inside
  dsimp only [v] at observed
  rw [show off % 1536 % 192 = off % 192 by omega] at observed
  exact observed

#axiomsClean candidateKeyCoreProjection_words

theorem executeWordsCandidate49 (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (inputs : MemoryAs s "candidate_vto_copy_21" 32768 (fun _ => bf one16))
    (weights : MemoryAs s "candidate_vto_copy_5" 917504
      (fun a => bf (if a / 256 % 448 = 0 ∧ a % 256 = 0 then keyWord else plus16)))
    (leftFit : 32768 ≤ b "candidate_vto_copy_21") (rightFit : 917504 ≤ b "candidate_vto_copy_5")
    (resultFit : 196608 ≤ b "candidate_vbmm") :
    ∃ t, Trace (model rest) b ((Kernels.candidate.surfaceBody.drop 320).take 4) s t ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm" ∨ 196608 ≤ off → t.mem r off = s.mem r off) ∧
      MemoryAs t "candidate_vbmm" 196608 (fun a => bf (headLane Bool.false (decide (a % 192 = 0)))) :=
  ⟨candidateKeyCoreProjectionResult rest 128 1536 s,
    by simpa only [widthCandidate49_exact] using
      candidateKeyCoreProjection_trace rest 128 1536 b s (Nat.le_refl _) (Nat.le_refl _) leftFit rightFit resultFit,
    candidateKeyCoreProjection_frame rest 128 1536 s (Nat.le_refl _) (Nat.le_refl _),
    candidateKeyCoreProjection_words rest 128 s (Nat.le_refl _) inputs weights⟩

#axiomsClean executeWordsCandidate49
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateMatrix
