import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FiniteAngles
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.OriginalAngleSource.Frequency
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateAngleSource.Frequency
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateAngles
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.FullAngleFrequency

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open local_mla_fa4_absorb_varlen_fwd
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_absorb_fwd.CandidateAngleCode
open local_mla_fa4_te_rope_absorb_fwd.CandidateAngles
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive withSincos)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (target_memory)

noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

private abbrev donorBody := OriginalAngleSource.donorBody
private abbrev former := OriginalAngleSource.former
private abbrev code := OriginalAngleSource.slice donorBody 186 25

private theorem source :
    (Exponent.code 32).surfaceBody ++ ((Power.code 32).surfaceBody ++
      ((Reciprocal.code 32).surfaceBody ++ ((Frequency.code 32).surfaceBody ++ (Angle.code 4096).surfaceBody))) =
      code := rfl

attribute [local irreducible] Exponent.evaluate Power.evaluate Reciprocal.evaluate Frequency.evaluate Angle.evaluate in
theorem numeric (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) former code s t ∧
      MemoryAs t "candidate_vmul_18" 4096 (fun i => fp (FiniteAngles.word i)) := by
  let m := primitive rest
  let a := (Exponent.evaluate m 32 s).val
  let b := (Power.evaluate m 32 a).val
  let c := (Reciprocal.evaluate m 32 b).val
  let d := (Frequency.evaluate m 32 c).val
  let t := (Angle.evaluate m 4096 d).val
  have ea := Exponent.trace m 32 s former (by decide) (by decide +kernel)
  have eb := Power.trace m 32 a former (by decide) (by decide +kernel) (by decide +kernel)
  have ec := Reciprocal.trace m 32 b former (by decide) (by decide +kernel) (by decide +kernel)
  have ed := Frequency.trace m 32 c former (by decide) (by decide +kernel) (by decide +kernel)
  have et := Angle.trace m 4096 d former (by decide) (by decide +kernel) (by decide +kernel)
  let args := withSincos rest
  have wa := exponents args 32 s (by decide)
  have wb := powers args 32 a (by decide) wa
  have wc := reciprocals args 32 b (by decide) wb
  have wd := frequencies args 32 c (by decide) wc
  have wt := FiniteAngles.readback rest d wd
  exact ⟨t, pin (ea.concat (eb.concat (ec.concat (ed.concat et)))) source, wt⟩

attribute [local irreducible] relabel Kernels.original in
theorem reference (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) OriginalAngleSource.limits
        (OriginalAngleSource.slice OriginalAngleSource.targetBody 84 25) s t ∧
      MemoryAs t "vmul_8" 4096 (fun i => fp (FiniteAngles.word i)) := by
  let names := OriginalAngleSource.names
  obtain ⟨t, ran, words⟩ := numeric rest (relabel names.symm s)
  exact ⟨relabel names t, OriginalAngleSource.Frequency.transport (backend rest) s t ran,
    target_memory (names := names) rfl words⟩

attribute [local irreducible] relabel Kernels.candidate in
theorem candidate (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) CandidateAngleSource.limits
        (CandidateAngleSource.slice CandidateAngleSource.targetBody 84 25) s t ∧
      MemoryAs t "candidate_vmul_8" 4096 (fun i => fp (FiniteAngles.word i)) := by
  let names := CandidateAngleSource.names
  obtain ⟨t, ran, words⟩ := numeric rest (relabel names.symm s)
  exact ⟨relabel names t, CandidateAngleSource.Frequency.transport (backend rest) s t ran,
    target_memory (names := names) rfl words⟩

#axiomsClean numeric
#axiomsClean reference
#axiomsClean candidate
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.FullAngleFrequency
