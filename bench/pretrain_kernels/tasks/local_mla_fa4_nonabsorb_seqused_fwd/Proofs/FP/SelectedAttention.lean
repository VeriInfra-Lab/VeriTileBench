import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.CandidateWideScore
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At807
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.FirstValues
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.SelectedOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At877
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelDistribution.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.FirstPanel

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.SelectedAttention
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp model MemoryAs read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_cp_absorb_fwd.ProjectionSource (machine)
open local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords (base)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
open BufferBounds (bounds)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 18500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
private abbrev body := Kernels.candidate.surfaceBody

open local_mla_fa4_absorb_seqused_fwd.CandidatePreparation (Prefix)
open local_mla_fa4_absorb_seqused_fwd.PanelFirstRow (First FirstRow weight16)
open local_mla_fa4_absorb_fwd
open VeriTile.Triton.FP.NonAbsorbWideScore (scoreWord)
open PanelSafety.Matrix.At803.At803 (word)
private theorem keep_heads {s t : State Word} {r : RegionName} {side : Bool} {M : Algebra Word} {code : List ComputeStmt}
    (run : Trace M bounds code s t) (free : code.all (avoids r) = Bool.true)
    (input : SelectedHeads.FirstHeads s r side) : SelectedHeads.FirstHeads t r side where
  first g := (preserved M r _ code free s t run.ran).trans (input.first g)
  later g j off := by
    obtain ⟨sign,cell⟩ := input.later g j off
    exact ⟨sign,(preserved M r _ code free s t run.ran).trans cell⟩

private theorem keep_packed {s t : State Word} {r : RegionName} {side : Bool} {M : Algebra Word} {code : List ComputeStmt}
    (run : Trace M bounds code s t) (free : code.all (avoids r) = Bool.true)
    (input : SelectedHeads.Packed s r side) : SelectedHeads.Packed t r side where
  first g := (preserved M r _ code free s t run.ran).trans (input.first g)
  later g j off := by
    obtain ⟨sign,cell⟩ := input.later g j off
    exact ⟨sign,(preserved M r _ code free s t run.ran).trans cell⟩

theorem heads_and_score (rest : Algebra Word) (s : State Word) (ready : Prefix s) :
    ∃ t, Trace (machine rest) bounds (slice body 803 32) s t ∧
      First t "candidate_vbmm_26" (fp scoreWord) ∧ MemoryAs t "candidate_vbmm_25" 98304 (fun _ => bf plus16) := by
  let m := base rest
  obtain ⟨a,key,k⟩ := PanelSafety.Matrix.At803.At803.execute_words m s ready.keyLatent ready.projected.keyHeads
  have lat : PanelSafety.Matrix.At807.At807.Latent a := fun i hi l =>
    (preserved _ "candidate_vcat_7" i _ (by decide +kernel) s a key.ran).trans (ready.keyLatent i hi l)
  obtain ⟨b,value,v⟩ := PanelSafety.Matrix.At807.At807.execute_words m a lat
    (keep key (by decide +kernel) ready.projected.keyHeads)
  have first := key.concat value
  let c := (PanelSafety.Pointwise.At811.At811.evaluate m 49152 b).val
  have qc := PanelSafety.Pointwise.At811.At811.evaluate_trace m b
  have queryZero : local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords.ZeroMemory b "candidate_vcat_5" 147456 := by
    intro i hi
    obtain ⟨sign,w⟩ := ready.queryRotary i hi
    exact ⟨sign,(preserved _ "candidate_vcat_5" i _ (by decide +kernel) s b first.ran).trans w⟩
  have query := SelectedHeads.Query.heads m b (keep first (by decide +kernel) ready.projected.query) queryZero
  let d := (PanelSafety.Pointwise.At816.At816.evaluate m 147456 c).val
  have kd := PanelSafety.Pointwise.At816.At816.evaluate_trace m c
  have keyZero : local_mla_fa4_absorb_seqused_fwd.CandidatePackedKey.Rotary c := by
    intro i hi active
    obtain ⟨sign,w⟩ := ready.keyRotary i hi active
    exact ⟨sign,(preserved _ "candidate_vcat_7" i _ (by decide +kernel) s c (first.concat qc).ran).trans w⟩
  have keys := SelectedHeads.Key.heads m c (keep (value.concat qc) (by decide +kernel) k) keyZero
  let e := (PanelSafety.Pointwise.At821.At821.evaluate m 49152 d).val
  let f := (PanelSafety.Pointwise.At826.At826.evaluate m 49152 e).val
  have qe := PanelSafety.Pointwise.At821.At821.evaluate_trace m d
  have kf := PanelSafety.Pointwise.At826.At826.evaluate_trace m e
  have qwide := SelectedHeads.Query.readback m 49152 d (by decide) (keep_heads kd (by decide +kernel) query)
  have kwide := SelectedHeads.Key.readback m 49152 e (by decide) (keep_heads qe (by decide +kernel) keys)
  obtain ⟨t,dot,score,_⟩ := CandidateWideScore.execute m f (keep_packed kf (by decide +kernel) qwide) kwide
  have after := qc.concat (kd.concat (qe.concat (kf.concat dot)))
  exact ⟨t,pin (first.concat after) (by rfl),score,keep after (by decide +kernel) v⟩

private theorem distribution (rest : Algebra Word) (s : State Word) (logit : First s "candidate_vbmm_26" (fp scoreWord)) :
    ∃ t, Trace (machine rest) bounds (slice body 835 38) s t ∧ FirstRow t "candidate_vto_copy_42" 8 (fun j => bf (weight16 j)) := by
  let n := PanelDistribution.names
  have old : First (relabel n.symm s) "candidate_vadd_18" (fp scoreWord) := by
    intro g
    change s.mem (n.regions "candidate_vadd_18") _ = _
    rw [show n.regions "candidate_vadd_18" = "candidate_vbmm_26" by decide +kernel,logit g]
  obtain ⟨t,run,w⟩ := local_mla_fa4_absorb_seqused_fwd.FirstPanel.probabilities_from_score rest (relabel n.symm s) old
  refine ⟨_,PanelDistribution.Block.transport (machine rest) s t run,?_⟩
  intro g i
  have cell := relabel_mem n t "candidate_vto_copy_56" (g.val * 1024 + i.val)
  rw [show n.regions "candidate_vto_copy_56" = "candidate_vto_copy_42" by decide +kernel] at cell
  exact cell.trans (w g i)

private theorem reorder (rest : Algebra Word) (s : State Word) (len : Nat) (fit : 1024 ≤ len) (value : FirstValues.ZeroRows s) :
    SelectedOutput.SelectedPanel (PanelSafety.Pointwise.At877.At877.evaluate (base rest) len s).val := by
  intro g i
  let off := g.val * 128 + i.val
  have hg := g.isLt
  have hi := i.isLt
  have inside : off < len := by dsimp [off]; omega
  have row : off / 1024 % 32 = 0 := by dsimp [off]; omega
  have head : off / 128 % 8 = g.val := by dsimp [off]; omega
  have lane : off % 128 = i.val := by dsimp [off]; omega
  change (PanelSafety.Pointwise.At877.At877.evaluate (base rest) len s).val.mem "candidate_vcat_28" off = _
  simp only [PanelSafety.Pointwise.At877.At877.evaluate]
  erw [dense_at len "candidate_vcat_28" _ _ off inside]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,integralFloorDiv,integralMod,ofFloat,toFloat,row,head,lane]
  have addr : (g.val * 4096 + i.val) / 4096 % 8 * 4096 + (g.val * 32 % 32) * 128 + i.val = g.val * 4096 + i.val := by omega
  change Cell.mk .bf16 ((machine rest).cast none .bf16 .bf16 ((s.mem "candidate_vbmm_27" _).read .bf16)) = _
  first | rw [addr,value g i,read_bf] | simp [show (g.val * 4096 + i.val) / 4096 % 8 = g.val by omega, value g i, read_bf]
  rfl

theorem execute (rest : Algebra Word) (s : State Word) (ready : Prefix s) :
    ∃ t, Trace (machine rest) bounds (slice body 803 79) s t ∧ SelectedOutput.SelectedPanel t := by
  obtain ⟨u,dot,x,v⟩ := heads_and_score rest s ready
  obtain ⟨b,prob,p⟩ := distribution rest u x
  obtain ⟨h,weighted,zero⟩ := FirstValues.execute (base rest) b p (keep prob (by decide +kernel) v)
  have out := PanelSafety.Pointwise.At877.At877.evaluate_trace (base rest) h
  exact ⟨_,pin (dot.concat (prob.concat (weighted.concat out))) (by rfl),reorder rest h 32768 (by decide) zero⟩
#axiomsClean heads_and_score
#axiomsClean distribution
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.SelectedAttention
