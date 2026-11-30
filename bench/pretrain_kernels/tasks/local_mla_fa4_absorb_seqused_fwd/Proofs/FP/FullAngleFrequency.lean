import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.FiniteAngles
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateAngles
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.FullAngleFrequency

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_seqused_fwd.FrequencyCode
open local_mla_fa4_absorb_seqused_fwd.FrequencyWords
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive withSincos)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (target_memory)

noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

private abbrev donorBody := Kernels.original.surfaceBody
private abbrev former := BufferBounds.bounds
private abbrev code := (donorBody.drop 84).take 25

private theorem source :
    (Exponent.code 32).surfaceBody ++ ((Power.code 32).surfaceBody ++
      ((Reciprocal.code 32).surfaceBody ++ ((Frequency.code 32).surfaceBody ++ (Angle.code 9216).surfaceBody))) =
      code := rfl

attribute [local irreducible] Exponent.evaluate Power.evaluate Reciprocal.evaluate Frequency.evaluate Angle.evaluate in
theorem numeric (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) former code s t ∧
      MemoryAs t "vmul_8" 9216 (fun i => fp (FiniteAngles.word i)) := by
  let m := primitive rest
  let a := (Exponent.evaluate m 32 s).val
  let b := (Power.evaluate m 32 a).val
  let c := (Reciprocal.evaluate m 32 b).val
  let d := (Frequency.evaluate m 32 c).val
  let t := (Angle.evaluate m 9216 d).val
  have ea := Exponent.trace m 32 s former (by decide) (by decide +kernel)
  have eb := Power.trace m 32 a former (by decide) (by decide +kernel) (by decide +kernel)
  have ec := Reciprocal.trace m 32 b former (by decide) (by decide +kernel) (by decide +kernel)
  have ed := Frequency.trace m 32 c former (by decide) (by decide +kernel) (by decide +kernel)
  have et := Angle.trace m 9216 d former (by decide) (by decide +kernel) (by decide +kernel)
  let args := withSincos rest
  have wa := exponents args 32 s (by decide)
  have wb := powers args 32 a (by decide) wa
  have wc := reciprocals args 32 b (by decide) wb
  have wd := frequencies args 32 c (by decide) wc
  have wt := FiniteAngles.readback rest d wd
  exact ⟨t, pin (ea.concat (eb.concat (ec.concat (ed.concat et)))) source, wt⟩

#axiomsClean numeric
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.FullAngleFrequency
