import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateEarlier
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidatePlacement
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.HeadReduceSource.Block

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateHeadReduce
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16 store16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model keyWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16 Zero32)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next)
open local_mla_fa4_te_rope_nonabsorb_wgrad.Models (candidateBackend)
open local_mla_fa4_te_rope_nonabsorb_dx
open local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine (machine configured)

noncomputable section
set_option maxRecDepth 34500
set_option maxHeartbeats 23000000
attribute [local irreducible] relabel

private abbrev body := local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate.surfaceBody
private abbrev caps := local_mla_fa4_te_rope_nonabsorb_dx.BufferBounds.bounds
private abbrev slice (i n : Nat) := (body.drop i).take n
private abbrev profile := local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine.profile

private theorem stitch {M : Algebra Word} {s a t : State Word} (i k n : Nat)
    (fst : Trace M caps (slice i k) s a) (snd : Trace M caps (slice (i+k) n) a t) :
    Trace M caps (slice i (k+n)) s t := next i k n fst snd

private theorem add_zero (rest : Algebra Word) (precision : Option ComputeDType) :
    (model (profile rest)).binary precision .bf16 .add (store16 plus16) (store16 plus16) = store16 plus16 := by
  change store16 (FP.add .ieeeValue plus16 plus16) = _
  exact congrArg store16 (by decide +kernel)

structure Joined (s : State Word) : Prop where
  values : Zero16 s "candidate_vadd_8" 262144
  keys : Zero16 s "candidate_vadd_9" 393216
  queries : Zero16 s "candidate_vadd_10" 393216

private theorem join (rest : Algebra Word) (s : State Word)
    (lateValues : Zero16 s "candidate_vslice_backward" 262144)
    (lateKeys : Zero16 s "candidate_vslice_backward_1" 393216)
    (lateQueries : Zero16 s "candidate_vslice_backward_2" 393216)
    (values : Zero16 s "candidate_vbmm_12" 131072)
    (keys : Zero32 s "candidate_vbmm_14" 196608)
    (queries : Zero32 s "candidate_vbmm_15" 196608) :
    ∃ t, Trace (machine rest) caps (slice 538 40) s t ∧ Joined t := by
  let M := profile rest
  obtain ⟨a,r0,v⟩ := CandidateDense.Stage538.execute_zero M s values
  obtain ⟨b,r1,allValues⟩ := CandidateDense.Stage543.execute_zero M a (add_zero rest)
    (keep r0 (by decide +kernel) lateValues) v
  have toB := r0.concat r1
  obtain ⟨c,r2,k⟩ := CandidateDense.Stage548.execute_zero M b (keep toB (by decide +kernel) keys)
  obtain ⟨d,r3,k'⟩ := CandidateDense.Stage553.execute_zero M c k
  have toD := toB.concat (r2.concat r3)
  obtain ⟨e,r4,allKeys⟩ := CandidateDense.Stage558.execute_zero M d (add_zero rest)
    (keep toD (by decide +kernel) lateKeys) k'
  have toE := toD.concat r4
  obtain ⟨f,r5,q⟩ := CandidateDense.Stage563.execute_zero M e (keep toE (by decide +kernel) queries)
  obtain ⟨g,r6,q'⟩ := CandidateDense.Stage568.execute_zero M f q
  have toG := toE.concat (r5.concat r6)
  obtain ⟨t,r7,allQueries⟩ := CandidateDense.Stage573.execute_zero M g (add_zero rest)
    (keep toG (by decide +kernel) lateQueries) q'
  have layout :
      slice 538 5 ++ (slice 543 5 ++ (slice 548 5 ++ (slice 553 5 ++
        (slice 558 5 ++ (slice 563 5 ++ (slice 568 5 ++ slice 573 5)))))) = slice 538 40 := rfl
  exact ⟨t,pin (r0.concat (r1.concat (r2.concat (r3.concat (r4.concat (r5.concat (r6.concat r7))))))) layout,
    ⟨keep (r2.concat (r3.concat (r4.concat (r5.concat (r6.concat r7))))) (by decide +kernel) allValues,
     keep (r5.concat (r6.concat r7)) (by decide +kernel) allKeys,allQueries⟩⟩

private theorem zeros {s : State Word} {r : RegionName} {n : Nat}
    (words : MemoryAs s r n (fun _ => bf plus16)) : ZeroMemory s r n :=
  fun i live => ⟨Bool.false, words i live⟩

attribute [local irreducible] local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate in
private theorem reduce_heads (rest : Algebra Word) (s : State Word) (grads : Joined s)
    (weights : CandidateMatrix.HeadValues.Coefficients s) :
    ∃ t, Trace (machine rest) caps (slice 578 24) s t ∧
      MemoryAs t "candidate_vsum_1" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vselect_backward" 65536 (fun _ => bf plus16) := by
  obtain ⟨a, rowSum, keySum⟩ := RotaryAdjoint.Stage578.execute_zero rest s grads.keys
  obtain ⟨b, valuesDot, values⟩ := CandidateMatrix.HeadValues.execute rest a
    (zeros (keep rowSum (by decide +kernel) grads.values)) (keep rowSum (by decide +kernel) weights)
  have firstDot := stitch 578 6 4 rowSum valuesDot
  obtain ⟨c, keysDot, keys⟩ := CandidateMatrix.HeadKeys.execute rest b
    (zeros (keep firstDot (by decide +kernel) grads.keys)) (keep firstDot (by decide +kernel) weights)
  have both := stitch 578 10 4 firstDot keysDot
  obtain ⟨d, join, combined⟩ := RotaryAdjoint.Stage592.execute_positive rest c
    (keep keysDot (by decide +kernel) values) keys
  have summed := stitch 578 14 5 both join
  obtain ⟨t, choose, latent⟩ := RotaryAdjoint.Stage597.execute_positive rest d combined
  have tail := stitch 584 4 4 valuesDot keysDot
  have tail := stitch 584 8 5 tail join
  have tail := stitch 584 13 5 tail choose
  exact ⟨t, stitch 578 19 5 summed choose, keep tail (by decide +kernel) keySum, latent⟩


theorem execute (rest : Algebra Word) (s : State Word)
    (late : CandidatePlacement.Placed s) (early : CandidateEarlier.Result s)
    (weights : MemoryAs s "candidate_vto_copy_5" 524288
      (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16))) :
    ∃ t, Trace (machine rest) HeadReduceSource.limits
      (HeadReduceSource.slice HeadReduceSource.targetBody 493 64) s t ∧
      Zero16 t "candidate_vsum_1" 16384 ∧ Zero16 t "candidate_vselect_backward" 65536 ∧
      Zero16 t "candidate_vadd_10" 393216 := by
  let names := HeadReduceSource.names
  obtain ⟨a, ra, joined⟩ := join rest (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) late.values)
    (source_memory (names := names) (by decide +kernel) late.keys)
    (source_memory (names := names) (by decide +kernel) late.queries)
    (source_memory (names := names) (by decide +kernel) early.values)
    (source_memory (names := names) (by decide +kernel) early.keys)
    (source_memory (names := names) (by decide +kernel) early.query)
  obtain ⟨t, rt, sum, latent⟩ := reduce_heads rest a joined
    (keep ra (by decide +kernel) (source_memory (names := names) (by decide +kernel) weights))
  have moves := HeadReduceSource.Block.transport (machine rest) s t (stitch 538 40 24 ra rt)
  exact ⟨relabel names t, moves, target_memory (names := names) (by decide +kernel) sum,
    target_memory (names := names) (by decide +kernel) latent,
    target_memory (names := names) (by decide +kernel) (keep rt (by decide +kernel) joined.queries)⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateHeadReduce
