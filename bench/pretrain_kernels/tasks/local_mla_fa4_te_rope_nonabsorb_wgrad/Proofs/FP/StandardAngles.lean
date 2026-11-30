import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateAngles
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.ProjectionRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.StandardAngles

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_absorb_fwd
open CandidateAngleCode
open CandidateAngles (OriginLanes)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp read_fp canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.PermutePair (store32)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev bounds := local_mla_fa4_te_rope_nonabsorb_fwd.BufferBounds.bounds
private abbrev candidateSource := local_mla_fa4_te_rope_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev profile (rest : Algebra Word) := witnessRest (AngleWords.profile rest)

private theorem partition :
    (candidateSource.drop 186).take 5 ++ ((candidateSource.drop 191).take 5 ++
      ((candidateSource.drop 196).take 5 ++ ((candidateSource.drop 201).take 5 ++
        (candidateSource.drop 206).take 5))) = (candidateSource.drop 186).take 25 := rfl

private theorem bind {M : Algebra Word} {s t : State Word} {source target : List ComputeStmt}
    (ran : Trace M bounds source s t) (exactSource : source = target) :
    Trace M bounds target s t := exactSource ▸ ran

private def frequency (lane : Fin 32) : FP.Value .fp32 :=
  FP.div .ieeeValue one32 (AngleWords.power lane)

def angle (row : Fin 128) (lane : Fin 32) : FP.Value .fp32 :=
  FP.mul .ieeeValue (FP.round .fp32 .ieeeValue (row.val : Rat)) (frequency lane)

def table (i : Nat) : FP.Value .fp32 :=
  angle ⟨i / 32 % 128, Nat.mod_lt _ (by decide)⟩ ⟨i % 32, Nat.mod_lt _ (by decide)⟩

private theorem finite_launch : ∀ (row : Fin 128) (lane : Fin 32), (angle row lane).toRat?.isSome = Bool.true := by
  decide +kernel

theorem finite (i : Nat) : ∃ q, (table i).toRat? = some q :=
  Option.isSome_iff_exists.mp (finite_launch _ _)

theorem words (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 4096 ≤ rows)
    (input : OriginLanes s "candidate_vmul_17" frequency) :
    MemoryAs (Angle.evaluate (profile rest) rows s).val "candidate_vmul_18" 4096
      (fun i => fp (table i)) := by
  intro i live
  let lane : Fin 32 := ⟨i % 32, Nat.mod_lt _ (by decide)⟩
  have frequency : s.mem "candidate_vmul_17" (i % 32) = fp (frequency lane) := input lane
  simp only [Angle.evaluate]
  rw [dense_at rows "candidate_vmul_18" _ _ i (live.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [frequency, read_fp]
  rfl

attribute [local irreducible] Exponent.evaluate Power.evaluate Reciprocal.evaluate Frequency.evaluate Angle.evaluate local_mla_fa4_te_rope_absorb_fwd.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (ProjectionRun.backend rest) bounds ((candidateSource.drop 186).take 25) s t ∧
      MemoryAs t "candidate_vmul_18" 4096 (fun i => fp (table i)) := by
  let m := profile rest
  let a := (Exponent.evaluate m 32 s).val
  let b := (Power.evaluate m 32 a).val
  let c := (Reciprocal.evaluate m 32 b).val
  let d := (Frequency.evaluate m 32 c).val
  let t := (Angle.evaluate m 4096 d).val
  have ra := bind (Exponent.trace m 32 s bounds (by decide) (by decide +kernel)) Exponent.source
  have rb := bind (Power.trace m 32 a bounds (by decide) (by decide +kernel) (by decide +kernel)) Power.source
  have rc := bind (Reciprocal.trace m 32 b bounds (by decide) (by decide +kernel) (by decide +kernel))
    Reciprocal.source
  have rd := bind (Frequency.trace m 32 c bounds (by decide) (by decide +kernel) (by decide +kernel))
    Frequency.source
  have rt := bind (Angle.trace m 4096 d bounds (by decide) (by decide +kernel) (by decide +kernel)) Angle.source
  have ea := CandidateAngles.exponents rest 32 s (Nat.le_refl _)
  have pb := CandidateAngles.powers rest 32 a (Nat.le_refl _) ea
  have rcWords := CandidateAngles.reciprocals rest 32 b (Nat.le_refl _) pb
  have fd := CandidateAngles.frequencies rest 32 c (Nat.le_refl _) rcWords
  exact ⟨t, bind (ra.concat (rb.concat (rc.concat (rd.concat rt)))) partition,
    words rest 4096 d (by decide) fd⟩

#axiomsClean finite
#axiomsClean words
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.StandardAngles
