import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateValueMatrixWords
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

theorem matrixFrameCandidate50 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate50 rows cols s) (colsFit : cols≤2048) (rowsFit : rows≤128)
    (r : RegionName) (off : Nat) (outside : r≠"candidate_vbmm_1" ∨ 262144≤off) :
    (workCandidate50 rest rows cols s 0 axes).val.mem r off=s.mem r off := by
  simp only [workCandidate50]
  exact State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vbmm_1"
    (fun j=>0*262144+ j.1.val*2048+j.2.1.val) _ _ r off
    (outside.imp_right (fun age j _ => by
      have h1 := j.1.isLt
      have h2 := j.2.1.isLt
      change off ≠ 0*262144+ j.1.val*2048+j.2.1.val
      omega)) _

#axiomsClean matrixFrameCandidate50

private theorem prepareCandidate50_mem (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    (prepareCandidate50 rest rows cols s).val.mem = s.mem := rfl

#axiomsClean matrixFrameCandidate50
#axiomsClean prepareCandidate50_mem

private def candidateValueCoreProjectionResult (rest : Algebra Word) (rows cols : Nat) (s : State Word) : State Word :=
  (workCandidate50 rest rows cols (prepareCandidate50 rest rows cols s).val 0
    (preparedCandidate50 rest rows cols s)).val

attribute [local irreducible] prepareCandidate50 workCandidate50 in
private theorem candidateValueCoreProjection_trace (rest : Algebra Word) (rows cols : Nat)
    (b : RegionName → Nat) (s : State Word) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 2048)
    (leftFit : 32768 ≤ b "candidate_vto_copy_21") (rightFit : 917504 ≤ b "candidate_vto_copy_5")
    (resultFit : 262144 ≤ b "candidate_vbmm_1") :
    Trace (model rest) b (widthCandidate50 rows cols).surfaceBody s
      (candidateValueCoreProjectionResult rest rows cols s) := by
  let initial := prepareCandidate50 rest rows cols s
  let ready := preparedCandidate50 rest rows cols s
  let work := workCandidate50 rest rows cols initial.val 0 ready
  have first : Trace (model rest) b (startCandidate50 rows cols) s initial.val :=
    ⟨initial.property, safePrepareCandidate50 rest rows cols s b⟩
  have last : Trace (model rest) b (bodyCandidate50 rows cols)
      (initial.val.setReg "r63_group" .nat [] (fun _ => 0)) work.val :=
    ⟨work.property, safeWorkCandidate50 rest rows cols initial.val 0 ready b
      rowsFit colsFit (by decide) leftFit rightFit resultFit⟩
  rw [splitCandidate50]
  exact first.concat (single_loop (model rest) b "r63_group" _ _ _ last)

#axiomsClean candidateValueCoreProjection_trace

attribute [local irreducible] prepareCandidate50 workCandidate50 in
private theorem candidateValueCoreProjection_frame (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (rowsFit : rows ≤ 128) (colsFit : cols ≤ 2048) (r : RegionName) (off : Nat)
    (outside : r ≠ "candidate_vbmm_1" ∨ 262144 ≤ off) :
    (candidateValueCoreProjectionResult rest rows cols s).mem r off = s.mem r off := by
  let initial : State Word := (prepareCandidate50 rest rows cols s).val
  let axes : AxesCandidate50 rows cols initial := preparedCandidate50 rest rows cols s
  let final : State Word := (workCandidate50 rest rows cols initial 0 axes).val
  change final.mem r off = s.mem r off
  have kept : final.mem r off = initial.mem r off :=
    matrixFrameCandidate50 rest rows cols initial axes colsFit rowsFit r off outside
  have before : initial.mem r off = s.mem r off :=
    congrArg (fun mem : RegionName → Nat → Cell Word => mem r off)
      (prepareCandidate50_mem rest rows cols s)
  exact kept.trans before

#axiomsClean candidateValueCoreProjection_frame

attribute [local irreducible] prepareCandidate50 workCandidate50 in
private theorem candidateValueCoreProjection_words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (rowsFit : rows ≤ 128)
    (inputs : MemoryAs s "candidate_vto_copy_21" 32768 (fun _ => bf one16))
    (weights : MemoryAs s "candidate_vto_copy_5" 917504
      (fun a => bf (if a / 256 % 448 = 0 ∧ a % 256 = 0 then keyWord else plus16))) :
    MemoryAs (candidateValueCoreProjectionResult rest rows 2048 s) "candidate_vbmm_1" (rows * 2048)
      (fun a => bf (plus16)) := by
  let initial : State Word := (prepareCandidate50 rest rows 2048 s).val
  have mem : initial.mem = s.mem := prepareCandidate50_mem rest rows 2048 s
  have newLeft : MemoryAs initial "candidate_vto_copy_21" 32768 (fun _ => bf one16) := by
    intro i inside
    rw [mem]
    exact inputs i inside
  have newRight : MemoryAs initial "candidate_vto_copy_5" 917504
      (fun a => bf (if a / 256 % 448 = 0 ∧ a % 256 = 0 then keyWord else plus16)) := by
    intro i inside
    rw [mem]
    exact weights i inside
  let v (col : Fin 2048) := bf (headLane Bool.false (decide False))
  have readback (i : TileIndex [rows, 2048]) :
      (candidateValueCoreProjectionResult rest rows 2048 s).mem "candidate_vbmm_1" (i.1.val * 2048 + i.2.1.val) =
        v i.2.1 := by
    have written := wordsCandidate50 rest rows 2048 initial 0 (preparedCandidate50 rest rows 2048 s)
      rowsFit (Nat.le_refl _) newLeft newRight i
    simpa only [candidateValueCoreProjectionResult, Nat.zero_mul, Nat.zero_add, v] using written
  have flat := flattenWords (rows := rows) (width := 2048) "candidate_vbmm_1"
    (candidateValueCoreProjectionResult rest rows 2048 s) (by decide) v readback
  intro off inside
  have observed := flat off inside
  dsimp only [v] at observed
  exact observed

#axiomsClean candidateValueCoreProjection_words

theorem executeWordsCandidate50 (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (inputs : MemoryAs s "candidate_vto_copy_21" 32768 (fun _ => bf one16))
    (weights : MemoryAs s "candidate_vto_copy_5" 917504
      (fun a => bf (if a / 256 % 448 = 0 ∧ a % 256 = 0 then keyWord else plus16)))
    (leftFit : 32768 ≤ b "candidate_vto_copy_21") (rightFit : 917504 ≤ b "candidate_vto_copy_5")
    (resultFit : 262144 ≤ b "candidate_vbmm_1") :
    ∃ t, Trace (model rest) b ((Kernels.candidate.surfaceBody.drop 324).take 4) s t ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vbmm_1" ∨ 262144 ≤ off → t.mem r off = s.mem r off) ∧
      MemoryAs t "candidate_vbmm_1" 262144 (fun a => bf (plus16)) :=
  ⟨candidateValueCoreProjectionResult rest 128 2048 s,
    by simpa only [widthCandidate50_exact] using
      candidateValueCoreProjection_trace rest 128 2048 b s (Nat.le_refl _) (Nat.le_refl _) leftFit rightFit resultFit,
    candidateValueCoreProjection_frame rest 128 2048 s (Nat.le_refl _) (Nat.le_refl _),
    candidateValueCoreProjection_words rest 128 s (Nat.le_refl _) inputs weights⟩

#axiomsClean executeWordsCandidate50
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateMatrix
