import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.RotaryPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.HeadPacking
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.FirstPanel
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Matrix.FirstValue
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.TailExecution.Span437
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.TailExecution.Span554
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice540
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice1113
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.FinalOutput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.CandidateExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf tokens model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs)
open local_mla_fa4_te_rope_cp_absorb_fwd.SortPublish (sortedIndices indices)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next keep)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
open local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords (base)
open ReferenceSource (limits)
open ProjectionSource (body machine)
open Matrix.Slice363
open Matrix.FirstValue
open Pointwise.Slice540
open Pointwise.Slice1113

noncomputable section
set_option maxRecDepth 37000
set_option maxHeartbeats 24000000
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem retain_zero {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} (run : Trace M limits code s t)
    (frame : code.all (avoids r) = Bool.true) (zero : ZeroMemory s r n) : ZeroMemory t r n := by
  intro i hi
  obtain ⟨sign, equal⟩ := zero i hi
  exact ⟨sign, (preserved M r i code frame s t run.ran).trans equal⟩

private theorem first_value_join (M : Algebra Word) (s : State Word) (data : At433.FirstRows s) :
    MemoryAs (At549.evaluate M 32768 s).val "candidate_vcat_8" 1024 (fun _ => bf plus16) := by
  intro i hi
  let g : Fin 8 := ⟨i / 128, by omega⟩
  let lane : Fin 128 := ⟨i % 128, Nat.mod_lt _ (by decide)⟩
  have off : i = g.val * 128 + lane.val := by dsimp [g, lane]; omega
  rw [off, At549.first_mem M 32768 s g lane (by decide), data g lane, read_bf]
  rfl

private theorem output_join (M : Algebra Word) (s : State Word)
    (data : MemoryAs s "candidate_vcat_8" 1024 (fun _ => bf plus16)) :
    FinalOutput.JoinedHeads (At1127.evaluate M 131072 s).val := by
  intro i
  rw [At1127.first_mem M 131072 s i (by decide), data i.val i.isLt, read_bf]
  rfl

private theorem surface : body.take 1149 = body := rfl

theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (pos : local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.inputWords s)
    (unusedTail : ∀ i, 65536 ≤ i → s.mem local_mla_fa4_te_rope_cp_absorb_fwd.TokenReorder.target i = bf (tokens i)) :
    ∃ t, Trace (machine rest) limits body s t ∧ t.mem "out" 0 = bf plus16 := by
  let M := base rest
  obtain ⟨a, ra, prepared⟩ := CandidatePrefix.execute rest s input pos unusedTail
  obtain ⟨b, rb, qRot, kRot, order, normalized, keyWeights, outputWeight, q⟩ :=
    RotaryPrefix.execute rest a prepared
  obtain ⟨c, rc, latent, rotary⟩ := KeyReorder.execute rest b order normalized kRot
  obtain ⟨d, rd, key⟩ := At363.execute_words M c latent (keep rc (by decide +kernel) keyWeights)
  have latentD : KeyReorder.Latent d KeyReorder.output := fun i hi lane =>
    (preserved (machine rest) KeyReorder.output i _ (by decide +kernel) c d rd.ran).trans (latent i hi lane)
  obtain ⟨e, re, value⟩ := At367.execute_words M d latentD
    (keep (next 353 10 4 rc rd) (by decide +kernel) keyWeights)
  have throughValue := next 353 14 4 (next 353 10 4 rc rd) re
  have qRotE := retain_zero throughValue (by decide +kernel) qRot
  have kRotE : KeyReorder.Rotary e KeyReorder.output := fun i => by
    obtain ⟨sign, word⟩ := rotary i
    exact ⟨sign, (preserved (machine rest) KeyReorder.output (256 + i.val) _
      (by decide +kernel) c e (next 363 4 4 rd re).ran).trans word⟩
  obtain ⟨f, rf, left, right⟩ := HeadPacking.execute M e
    (keep throughValue (by decide +kernel) q) qRotE (keep re (by decide +kernel) key) kRotE
  obtain ⟨g, rg, score, _⟩ := At391.execute_words M f left right
  obtain ⟨h, rh, weights⟩ := FirstPanel.probabilities rest g score
  have probsTrace := next 371 24 38 (next 371 20 4 rf rg) rh
  have valueH : MemoryAs h "candidate_vbmm_3" 131072 (fun _ => bf plus16) :=
    keep probsTrace (by decide +kernel) value
  obtain ⟨i, ri, first, _⟩ := At433.execute_formed M h weights valueH
  obtain ⟨j, rj⟩ := TailExecution.Span437.execute M i
  have firstJ : At433.FirstRows j := fun head off =>
    (preserved (machine rest) "candidate_vbmm_5" (head.val * 1536 + off.val) _
      (by decide +kernel) i j rj.ran).trans (first head off)
  let k := (At549.evaluate M 32768 j).val
  have rk := At549.evaluate_trace M j
  have firstK := first_value_join M j firstJ
  obtain ⟨l, rl⟩ := TailExecution.Span554.execute M k
  let m := (At1127.evaluate M 131072 l).val
  have rm := At1127.evaluate_trace M l
  have heads := output_join M l (keep rl (by decide +kernel) firstK)
  have throughProb := next 353 18 62 throughValue probsTrace
  have throughFirst := next 353 80 4 throughProb ri
  have through549 := next 353 84 112 throughFirst rj
  have through554 := next 353 196 5 through549 rk
  have through1127 := next 353 201 573 through554 rl
  have through1132 := next 353 774 5 through1127 rm
  have orderM : sortedIndices m := fun i =>
    (preserved (machine rest) indices i.val _ (by decide +kernel) b m through1132.ran).trans (order i)
  obtain ⟨t, rt, observed⟩ := FinalOutput.execute M m heads
    (keep through1132 (by decide +kernel) outputWeight) orderM
  have after353 := next 353 779 17 through1132 rt
  have tail := next 228 125 796 rb after353
  exact ⟨t, pin (pin (ra.concat tail) (List.take_add (l := body) (i := 228) (j := 921)).symm) surface, observed⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.CandidateExecution
