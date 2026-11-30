import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateSaved
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ForwardData
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.GeometryAll
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateForwardSource.Initial
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateForwardSource.KeyCast
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateForwardSource.OutputCast
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateForwardSource.Angles
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateForwardSource.QueryProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateForwardSource.KeyProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateForwardSource.Rotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateForwardSource.Pack
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateForwardSource.FirstSoftmax
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateForwardSource.SecondSoftmax
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateForwardSource.ThirdSoftmax
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.AttentionSaved
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceProbabilities (machine)
open CandidateForwardSource (names limits slice targetBody donorBody)
noncomputable section
set_option maxRecDepth 55000
set_option maxHeartbeats 22000000
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (finite_keep)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)

structure Saved (t : State Word) : Prop where
  rms : CandidateSaved.Data t
  prepared : local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.Prepared "candidate_" t
  cosine : FiniteMemory t "candidate_vto_copy_14" 8192
  sine : FiniteMemory t "candidate_vto_copy_15" 8192

theorem execute (rest : Algebra Word) (s : State Word) (data : local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.Input s) :
    ∃ t, Trace (machine rest) limits (targetBody.take 494) s (relabel names t) ∧ ForwardData.Active t ∧ Saved t := by
  let x := relabel names.symm s
  have inputs : local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.Input x :=
    ⟨source_memory (names := names) (by decide +kernel) data.tokens,
      source_memory (names := names) (by decide +kernel) data.queryProjection,
      source_memory (names := names) (by decide +kernel) data.queryBias,
      source_memory (names := names) (by decide +kernel) data.queryHeads,
      source_memory (names := names) (by decide +kernel) data.keyProjection,
      source_memory (names := names) (by decide +kernel) data.keyBias,
      source_memory (names := names) (by decide +kernel) data.keyHeads,
      source_memory (names := names) (by decide +kernel) data.outputWeights⟩
  obtain ⟨u, casts, weights⟩ := local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.candidate_prepares (local_mla_fa4_hd256_nonabsorb_varlen_fwd.GeometryBackend.startInput rest) x inputs
  rw [local_mla_fa4_hd256_nonabsorb_varlen_fwd.GeometryBackend.agree rest] at casts
  obtain ⟨a, geometry, cos, sin⟩ := GeometryAll.execute (local_mla_fa4_hd256_nonabsorb_varlen_fwd.GeometryBackend.geometricInput rest) u
  have prepared : local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.Prepared "candidate_" a :=
    ⟨keep geometry (by decide +kernel) weights.tokens,
      keep geometry (by decide +kernel) weights.queryWeights,
      keep geometry (by decide +kernel) weights.queryNorm,
      keep geometry (by decide +kernel) weights.queryHeads,
      keep geometry (by decide +kernel) weights.keyWeights,
      keep geometry (by decide +kernel) weights.keyNorm,
      keep geometry (by decide +kernel) weights.keyHeads,
      keep geometry (by decide +kernel) weights.outputWeights⟩
  have prefixTrace : Trace (machine rest) local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.bounds (donorBody.take 144) x a := pin (casts.concat geometry) (by rfl)
  obtain ⟨t, attended, active⟩ := ForwardData.execute rest a prepared cos sin
  let g := local_mla_fa4_hd256_nonabsorb_varlen_fwd.GeometryBackend.geometricInput rest
  let M := machine rest
  obtain ⟨v, query, _⟩ := local_mla_fa4_hd256_nonabsorb_varlen_fwd.QueryProjection.candidate g a prepared
  have carryPrepared {j k : State Word} {code : List ComputeStmt} (run : Trace M local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.bounds code j k)
      (free : (["input0", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_2",
        "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vto_copy_5", "candidate_vto_copy_6"] : List RegionName).all
        (fun r => code.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids r)) = Bool.true)
      (initial : local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.Prepared "candidate_" j) : local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.Prepared "candidate_" k :=
    ⟨keep run (List.all_eq_true.mp free _ (by decide)) initial.tokens,
      keep run (List.all_eq_true.mp free _ (by decide)) initial.queryWeights,
      keep run (List.all_eq_true.mp free _ (by decide)) initial.queryNorm,
      keep run (List.all_eq_true.mp free _ (by decide)) initial.queryHeads,
      keep run (List.all_eq_true.mp free _ (by decide)) initial.keyWeights,
      keep run (List.all_eq_true.mp free _ (by decide)) initial.keyNorm,
      keep run (List.all_eq_true.mp free _ (by decide)) initial.keyHeads,
      keep run (List.all_eq_true.mp free _ (by decide)) initial.outputWeights⟩
  obtain ⟨k, key, raw, _⟩ := local_mla_fa4_hd256_nonabsorb_varlen_fwd.KeyNormalization.candidate g v (carryPrepared query (by decide +kernel) prepared)
  have projected : Trace M local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.bounds (ForwardData.part 144 106) a k := pin (query.concat key) (by rfl)
  have saved := CandidateSaved.after_geometry g a k prepared projected raw
  have all : Trace M local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.bounds (ForwardData.part 144 106 ++ (ForwardData.part 250 88 ++ ForwardData.segments)) a t :=
    pin attended (by rfl)
  obtain ⟨k', front, remaining⟩ := split all
  have same : k' = k := Option.some.inj (front.ran.symm.trans projected.ran)
  subst k'
  have kept : Saved t := ⟨CandidateSaved.carry remaining (by decide +kernel) saved,
    carryPrepared attended (by decide +kernel) prepared, finite_keep attended (by decide +kernel) cos, finite_keep attended (by decide +kernel) sin⟩
  have old := prefixTrace.concat attended
  have layout : slice donorBody 0 70 ++ (slice donorBody 70 5 ++ (slice donorBody 75 5 ++ (slice donorBody 80 64 ++ (slice donorBody 144 57 ++ (slice donorBody 201 49 ++ (slice donorBody 250 70 ++ (slice donorBody 320 18 ++ (slice donorBody 338 52 ++ (slice donorBody 394 52 ++ (slice donorBody 450 52)))))))))) =
      donorBody.take 144 ++ (slice donorBody 144 194 ++ ForwardData.segments) := rfl
  open CandidateForwardSource in
    have actual := transfer (machine rest) _ _ s t (join Initial.correspondence (join KeyCast.correspondence (join OutputCast.correspondence (join Angles.correspondence (join QueryProjection.correspondence (join KeyProjection.correspondence (join Rotary.correspondence (join Pack.correspondence (join FirstSoftmax.correspondence (join SecondSoftmax.correspondence ThirdSoftmax.correspondence))))))))))
      (FP.AbsorbCandidateBounds.append (Initial.bounded _) (FP.AbsorbCandidateBounds.append (KeyCast.bounded _) (FP.AbsorbCandidateBounds.append (OutputCast.bounded _) (FP.AbsorbCandidateBounds.append (Angles.bounded _) (FP.AbsorbCandidateBounds.append (QueryProjection.bounded _) (FP.AbsorbCandidateBounds.append (KeyProjection.bounded _) (FP.AbsorbCandidateBounds.append (Rotary.bounded _) (FP.AbsorbCandidateBounds.append (Pack.bounded _) (FP.AbsorbCandidateBounds.append (FirstSoftmax.bounded _) (FP.AbsorbCandidateBounds.append (SecondSoftmax.bounded _) (ThirdSoftmax.bounded _))))))))))) (pin old layout.symm)
    exact ⟨t, pin actual (by rfl), active, kept⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.AttentionSaved
