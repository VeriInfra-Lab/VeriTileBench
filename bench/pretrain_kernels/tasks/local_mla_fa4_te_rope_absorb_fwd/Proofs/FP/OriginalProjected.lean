import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalProjectionBinding
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalTrigRun
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OriginalProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalProjected

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open ProjectionPrelude (Inputs Prepared)
open NormalizationWords (withKeyWidth)
open OriginalProjectionBinding (names)
open BufferBounds (bounds)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

private abbrev surface := Kernels.original.surfaceBody
private abbrev angleSource := (surface.drop 80).take 34 ++ (surface.drop 114).take 35
private abbrev projectionSource := (surface.drop 149).take 123

private theorem source : (surface.take 80 ++ (angleSource ++ projectionSource)) = surface.take 272 := by
  have angles : angleSource = (surface.drop 80).take 69 := by
    simpa only [angleSource, List.drop_drop] using
      (List.take_add (l := surface.drop 80) (i := 34) (j := 35)).symm
  have tail : (surface.drop 80).take 69 ++ projectionSource = (surface.drop 80).take 192 := by
    simpa only [projectionSource, List.drop_drop] using
      (List.take_add (l := surface.drop 80) (i := 69) (j := 123)).symm
  rw [angles, tail]
  exact (List.take_add (l := surface) (i := 80) (j := 192)).symm

private theorem keep {M : Algebra Word} {s t : State Word} {r : RegionName}
    {code : List ComputeStmt} {n : Nat} {word : Nat → Cell Word}
    (ran : Trace M bounds code s t) (readonly : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word := by
  intro i hi
  exact (preserved M r i code readonly s t ran.ran).trans (data i hi)

private theorem fixed_port {names : Renaming} {s : State Word} {r : RegionName}
    {n : Nat} {word : Nat → Cell Word} (same : names.regions r = r)
    (data : MemoryAs s r n word) : MemoryAs (relabel names s) r n word := by
  intro i hi
  conv => lhs; rw [← same]; rw [relabel_mem]
  exact data i hi

private theorem prepared {M : Algebra Word} {s t : State Word}
    (angle : Trace M bounds angleSource s t) (initial : Prepared "" s) :
    Prepared "" (relabel names.symm t) where
  tokens := fixed_port (by decide +kernel) (keep angle (by decide +kernel) initial.tokens)
  queryWeight := fixed_port (by decide +kernel) (keep angle (by decide +kernel) initial.queryWeight)
  queryGain := fixed_port (by decide +kernel) (keep angle (by decide +kernel) initial.queryGain)
  queryHeads := fixed_port (by decide +kernel) (keep angle (by decide +kernel) initial.queryHeads)
  keyWeight := fixed_port (by decide +kernel) (keep angle (by decide +kernel) initial.keyWeight)
  keyGain := fixed_port (by decide +kernel) (keep angle (by decide +kernel) initial.keyGain)
  keyHeads := fixed_port (by decide +kernel) (keep angle (by decide +kernel) initial.keyHeads)
  outputWeight := fixed_port (by decide +kernel) (keep angle (by decide +kernel) initial.outputWeight)

private theorem results {s : State Word} (data : OriginalProjection.Projected s) :
    OriginalProjection.Projected (relabel names s) where
  mask := fixed_port (by decide +kernel) data.mask
  query := fixed_port (by decide +kernel) data.query
  latent := fixed_port (by decide +kernel) data.latent
  keyValue := fixed_port (by decide +kernel) data.keyValue
  outputWeight := fixed_port (by decide +kernel) data.outputWeight

theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (ProjectionRun.backend (withKeyWidth rest)) bounds (surface.take 272) s t ∧
      OriginalProjection.Projected t ∧ OriginalTrigRun.Values t := by
  let model := ProjectionRun.backend (withKeyWidth rest)
  obtain ⟨p, preparedRun, setup⟩ := ProjectionRun.original (withKeyWidth rest) s input
  obtain ⟨q, angleRun, origin⟩ := OriginalAngleRun.execute (withKeyWidth rest) p
  obtain ⟨r, trigRun, trig⟩ := OriginalTrigRun.execute (withKeyWidth rest) q origin
  have angle := angleRun.concat trigRun
  obtain ⟨t, donor, observed⟩ := OriginalProjection.execute_prepared (AngleWords.profile (withKeyWidth rest))
    (relabel names.symm r) (prepared angle setup)
  rw [AngleWords.width_profile rest] at donor
  have allowed := OriginalProjectionBinding.capacities model (relabel names.symm r) donor.safe
  obtain ⟨ran, safe⟩ := OriginalProjectionBinding.bind.transfer model bounds r t donor.ran allowed
  have project : Trace model bounds projectionSource r (relabel names t) := ⟨ran, safe⟩
  refine ⟨relabel names t, ?_, results observed,
    ⟨keep project (by decide +kernel) trig.cos, keep project (by decide +kernel) trig.sin⟩⟩
  exact Eq.mp (congrArg (fun code => Trace model bounds code s (relabel names t)) source)
    (preparedRun.concat (angle.concat project))

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalProjected
