import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.MatrixCandidate44
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 13000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem matrix_frame_candidate44 (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesCandidate44 rows cols s) :
    MatrixFrame "candidate_vmm_2" s (workCandidate44 rest rows cols s axes).val := by
  intro r i other
  simp only [workCandidate44]
  refine (State.scatter_frame (ι:=TileIndex [rows,cols]) "candidate_vmm_2"
    (fun j => j.1.val*512+j.2.1.val) _ _ r i (Or.inl other) _).trans ?_
  rfl

attribute [local irreducible] prepareCandidate44 workCandidate44 in
theorem execute_candidate44_at (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (rows cols : Nat) (rowsFit : rows≤8) (colsFit : cols≤512) (s : State Word) :
    ∃ t, Trace (model rest) b (widthCandidate44 rows cols).surfaceBody s t ∧
      MatrixFrame "candidate_vmm_2" s t := by
  let a := prepareCandidate44 rest rows cols s
  let ready := preparedCandidate44 rest rows cols s
  let t := workCandidate44 rest rows cols a.val ready
  have init : Trace (model rest) b (startCandidate44 rows cols) s a.val :=
    ⟨a.property,safePrepareCandidate44 rest rows cols s b⟩
  have work : Trace (model rest) b (bodyCandidate44 rows cols) a.val t.val :=
    ⟨t.property,safeWorkCandidate44 rest rows cols a.val ready b rowsFit colsFit
      (fit "candidate_vto_copy_14" 2048 (by decide)) (fit "input3" 524288 (by decide))
      (fit "candidate_vmm_2" 4096 (by decide))⟩
  have mem : a.val.mem=s.mem := by unfold a prepareCandidate44; rfl
  refine ⟨t.val,?_,?_⟩
  · rw [splitCandidate44]
    exact init.concat work
  · intro r i other
    exact (matrix_frame_candidate44 rest rows cols a.val ready r i other).trans (congrFun (congrFun mem r) i)

theorem execute_candidate44 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, Trace (model rest) b candidate44.surfaceBody s t ∧ MatrixFrame "candidate_vmm_2" s t := by
  simpa only [widthCandidate44_exact] using execute_candidate44_at rest b fit 8 512
    (by decide) (by decide) s

#axiomsClean matrix_frame_candidate44
#axiomsClean execute_candidate44_at
#axiomsClean execute_candidate44
end
end VeriTile.Triton.FP.FA4MLA.Decode
