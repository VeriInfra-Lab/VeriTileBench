import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateValueDots
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OutputStage80

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateValueJoin

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
attribute [local irreducible] List.finRange TileShape.allIndices

open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.OutputStage80 (code code_exact evaluate safe)

def row (i : Nat) : Fin 128 := ⟨i / 4096 % 128, Nat.mod_lt _ (by decide)⟩

def word (i : Nat) : FP.Value .bf16 := CandidateValueWords.value (row i)

private abbrev valueRows (s : State Word) (r : RegionName) :=
  MemoryAs s r 524288 (fun i => bf (CandidateValueDots.rowWord i))

private theorem offset (i : Nat) (second : Nat)
    (start : second ≤ i / 4096 % 256)
    (inRow : i / 4096 % 256 - second < 128)
    (same : i / 4096 % 256 - second = i / 4096 % 128) :
    let j := ((i / 512 % 8 * 128 + (i / 4096 % 256 - second)) % 1024) * 512 + i % 512
    j < 524288 ∧ CandidateValueDots.rowWord j = word i := by
  let g := i / 512 % 8
  let q := i / 4096 % 256
  let j := (g * 128 + (q - second)) % 1024 * 512 + i % 512
  change j < 524288 ∧ _
  have grouped : (g * 128 + (q - second)) % 1024 = g * 128 + (q - second) := by
    have h : g < 8 := Nat.mod_lt _ (by decide)
    change second ≤ q at start
    change q - second < 128 at inRow
    omega
  refine ⟨by dsimp only [j]; omega, ?_⟩
  unfold CandidateValueDots.rowWord word row
  apply congrArg CandidateValueWords.value
  apply Fin.ext
  change j / 512 % 128 = i / 4096 % 128
  dsimp only [j]
  omega

private theorem joined (rest : Algebra Word) (rows : Nat) (s : State Word)
    (first : valueRows s "candidate_vmm_4") (second : valueRows s "candidate_vmm_6") :
    MemoryAs (evaluate rest rows s).val "candidate_vcat_2" rows (fun i => bf (word i)) := by
  intro i inside
  simp only [evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vcat_2" _ _ i inside]
  try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk,
    canonical_fp32_load]
  by_cases inFirst : i / 4096 % 256 < 128
  · have h := offset i 0 (by omega) (by omega) (by omega)
    simp only [inFirst, if_true, Nat.sub_zero] at h ⊢
    rw [first _ h.1, read_bf, h.2]
    rfl
  · have h := offset i 128 (by omega) (by omega) (by omega)
    simp only [inFirst, if_false]
    rw [second _ h.1, read_bf, h.2]
    rfl

attribute [local irreducible] Kernels.candidate evaluate relabel in
theorem execute (rest : Algebra Word) (s : State Word)
    (first : valueRows s "candidate_vmm_4") (second : valueRows s "candidate_vmm_6") :
    ∃ t, Trace (model rest) ReferenceTransport.bounds ((Kernels.candidate.surfaceBody.drop 478).take 5) s t ∧
      MemoryAs t "candidate_vcat_4" 1048576 (fun i => bf (word i)) := by
  let names := CandidateSource.valueJoinNames
  let b := ReferenceTransport.bounds
  let seed := relabel names.symm s
  let t := evaluate rest 1048576 seed
  have ran : Trace (model rest) (sourceBounds names b) (code 1048576).surfaceBody seed t.val :=
    ⟨t.property, safe rest 1048576 seed (sourceBounds names b)
      (by decide +kernel) (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have actual := pin ran code_exact
  have result := joined rest 1048576 seed (source_memory (names := names) (by decide +kernel) first)
    (source_memory (names := names) (by decide +kernel) second)
  exact ⟨relabel names t.val, CandidateSource.valueJoin.transfer_trace (model rest) b s t.val actual.ran actual.safe,
    target_memory (names := names) (by decide +kernel) result⟩

#axiomsClean joined
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateValueJoin
