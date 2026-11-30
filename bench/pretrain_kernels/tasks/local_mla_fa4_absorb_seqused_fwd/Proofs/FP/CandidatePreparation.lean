import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.CandidatePackedKey
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.Geometry
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.CandidateSelection.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.CandidateRotation.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.CandidatePreparation
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16 store16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_bf tokens model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_absorb_fwd
open BufferBounds (bounds)
noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
private abbrev body := Kernels.candidate.surfaceBody
private abbrev part (start len : Nat) := (body.drop start).take len

open FiniteAngleCast (FiniteMemory)
open ProjectionPrelude (Inputs)
open NormalizationWords (keyWidth)

def Selected (s : State Word) := s.mem "candidate_vcat_4" 64 = Cell.mk .int 192

structure Prefix (s : State Word) : Prop where
  projected : ProjectedRun.Result "candidate_" s
  queryRotary : ZeroMemory s "candidate_vcat_5" 147456
  keyLatent : CandidatePackedKey.Latent s
  keyRotary : CandidatePackedKey.Rotary s
  selection : Selected s

theorem keep_zeros {s t : State Word} {M : Algebra Word} {code : List ComputeStmt} {reg : RegionName} {size : Nat}
    (run : Trace M bounds code s t) (free : code.all (avoids reg) = Bool.true)
    (data : ZeroMemory s reg size) : ZeroMemory t reg size := by
  intro i hi
  obtain ⟨sign,word⟩ := data i hi
  exact ⟨sign,(preserved M reg i code free s t run.ran).trans word⟩

private theorem source_finite {names : Renaming} {s : State Word} {src dst : RegionName} {len : Nat}
    (port : names.regions src = dst) (data : FiniteMemory s dst len) :
    FiniteMemory (relabel names.symm s) src len := by
  intro i hi
  obtain ⟨v,w,h⟩ := data i hi
  refine ⟨v,?_,h⟩
  change s.mem (names.regions src) i = _
  rw [port,w]

private theorem target_zeros {names : Renaming} {s : State Word} {src dst : RegionName} {len : Nat}
    (port : names.regions src = dst) (data : ZeroMemory s src len) : ZeroMemory (relabel names s) dst len := by
  intro i hi
  obtain ⟨sign,w⟩ := data i hi
  exact ⟨sign,by rw [← port,relabel_mem,w]⟩

theorem rotations (rest : Algebra Word) (s : State Word) (proj : ProjectedRun.Result "candidate_" s)
    (cos : FiniteMemory s "candidate_vto_copy_14" 18432) (sin : FiniteMemory s "candidate_vto_copy_15" 18432) :
    ∃ t, Trace (backend rest) bounds (part 254 70) s t ∧ ZeroMemory t "candidate_vcat_5" 147456 ∧
      ZeroMemory t "candidate_vcat_6" 18432 := by
  let n := CandidateRotation.names
  let u := relabel n.symm s
  have cos0 : FiniteMemory u "vto_copy_14" 18432 := source_finite (names := n) (by decide +kernel) cos
  have sin0 : FiniteMemory u "vto_copy_15" 18432 := source_finite (names := n) (by decide +kernel) sin
  obtain ⟨a,ra,q,_⟩ := FullRotationRun.Query.execute rest u (source_memory (names := n) (by decide +kernel) proj.query) cos0 sin0
  obtain ⟨b,rb,k,_⟩ := FullRotationRun.Key.execute rest a
    (keep ra (by decide +kernel) (source_memory (names := n) (by decide +kernel) proj.latent))
    (Geometry.finite_keep ra (by decide +kernel) cos0) (Geometry.finite_keep ra (by decide +kernel) sin0)
  exact ⟨_, CandidateRotation.Block.transport _ s b (pin (ra.concat rb) (by rfl)),
    target_zeros (names := n) (by decide +kernel) (keep_zeros rb (by decide +kernel) q),
    target_zeros (names := n) (by decide +kernel) k⟩

theorem selection (M : Algebra Word) (s : State Word) :
    ∃ t, Trace M bounds (part 144 4) s t ∧ Selected t := by
  let n := CandidateSelection.names
  obtain ⟨t,ran,idx⟩ := Geometry.selection M (relabel n.symm s)
  have word := relabel_mem n t "vcat_4" 64
  rw [show n.regions "vcat_4" = "candidate_vcat_4" by decide +kernel] at word
  exact ⟨_,CandidateSelection.Block.transport M s t ran,word.trans idx⟩

theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (tokensAll : MemoryAs s "input0" 147456 (fun i => bf (tokens i)))
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = FP.PermutePair.store32 keyWidth) :
    ∃ t, Trace (backend rest) bounds (body.take 329) s t ∧ Prefix t := by
  obtain ⟨a,params,prepared,tokensReady⟩ := ParameterPreparation.candidate rest s input tokensAll
  obtain ⟨b,geo,cos,sin⟩ := Geometry.candidate rest a
  obtain ⟨c,sel,idx⟩ := selection (backend rest) b
  have before := geo.concat sel
  have operands : ProjectedRun.Operands "candidate_" c :=
    ⟨keep before (by decide +kernel) tokensReady,
     keep before (by decide +kernel) prepared.queryWeight,
     keep before (by decide +kernel) prepared.queryGain,
     keep before (by decide +kernel) prepared.queryHeads,
     keep before (by decide +kernel) prepared.keyWeight,
     keep before (by decide +kernel) prepared.keyGain,
     keep before (by decide +kernel) prepared.keyHeads,
     keep before (by decide +kernel) prepared.outputWeight⟩
  obtain ⟨d,proj,values⟩ := ProjectedRun.candidate (primitive rest) c divisor operands
  have middle := sel.concat proj
  obtain ⟨e,rot,q,k⟩ := rotations rest d values (Geometry.finite_keep middle (by decide +kernel) cos)
    (Geometry.finite_keep middle (by decide +kernel) sin)
  obtain ⟨t,pack,l,z⟩ := CandidatePackedKey.execute rest e (keep rot (by decide +kernel) values.normalized) k
  have tail := rot.concat pack
  refine ⟨t,pin (params.concat (before.concat (proj.concat tail))) (by rfl),
    ⟨⟨keep tail (by decide +kernel) values.query,
      keep tail (by decide +kernel) values.latent,
      keep tail (by decide +kernel) values.normalized,
      keep tail (by decide +kernel) values.keyHeads,
      keep tail (by decide +kernel) values.outputWeight⟩,
      keep_zeros pack (by decide +kernel) q,l,z,?_⟩⟩
  exact (preserved _ "candidate_vcat_4" 64 _ (by decide +kernel) c t (proj.concat tail).ran).trans idx

#axiomsClean rotations
#axiomsClean selection
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.CandidatePreparation
