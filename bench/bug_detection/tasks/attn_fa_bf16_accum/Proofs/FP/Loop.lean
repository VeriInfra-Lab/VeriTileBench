import bench.bug_detection.tasks.attn_fa_bf16_accum.Proofs.FP.Safety
import bench.bug_detection.tasks.attn_fa_bf16_accum.Proofs.FP.Memory
import bench.bug_detection.tasks.attn_fa_bf16_accum.Proofs.FP.CandidateValues

namespace VeriTile.Triton.FP.AttentionBF16Accum
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.OnlineSoftmax (profile)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

theorem key_loop (rest : Algebra Carrier) (n key : Nat) (limit : key≤n+3)
    (bounds : RegionName → Nat) (hv : (n+3)*width≤bounds "v") (hp : (n+3)*(n+3)≤bounds "probabilities")
    (s : State Carrier) (acc : Values Carrier .bf16 [n+3,width])
    (regs : AccumulatorRegisters rest (n+3) s acc)
    (stored : StoredRows s.mem (n+3)) (word : acc (focus n)=value16 (accumulatorWord key)) :
    ∃ t final,
      AccumulatorRegisters rest (n+3) t final ∧ final (focus n)=value16 roundedOutput ∧
      range (profile rest) "key" key (n+3) 1 (keyCode (n+3) width) s=some t ∧
      Safety.rangeSafe (profile rest) bounds "key" key (n+3) 1 (keyCode (n+3) width) s := by
  by_cases inside : key<n+3
  · let next := keyStage rest (n+3) key s acc regs
    have nextRegs := key_registers rest (n+3) key s acc regs
    have nextStored : StoredRows next.val.mem (n+3) := by rw [key_memory]; exact stored
    have nextWord := selected_candidate_step rest n key inside s.mem stored acc word
    obtain ⟨t,final,finalRegs,result,executed,safeTail⟩ := key_loop rest n (key+1) (by omega)
      bounds hv hp next.val (nextAccumulator rest (n+3) s.mem key acc) nextRegs nextStored nextWord
    have oneSafe := key_safe rest (n+3) key inside bounds hv hp s acc regs
    refine ⟨t,final,finalRegs,result,?_,?_⟩
    · rw [range.eq_1]
      simp only [Nat.one_ne_zero,if_false,inside,if_true,next.property,bind,Option.bind,executed]
    · rw [Safety.rangeSafe.eq_1]
      simp only [Nat.one_ne_zero,if_false,inside,if_true,next.property]
      exact ⟨oneSafe,safeTail⟩
  · have eq : key=n+3 := by omega
    subst key
    have nonzero : n+3≠0 := by omega
    refine ⟨s,acc,regs,?_,?_,?_⟩
    · simpa only [accumulatorWord,nonzero,if_false] using word
    · rw [range.eq_1]
      simp
    · rw [Safety.rangeSafe.eq_1]
      simp
termination_by n+3-key
decreasing_by omega

theorem stored_rows (rest : Algebra Carrier) (n : Nat) (s : State Carrier)
    (ready : ProbabilityRegisters rest (n+3) s) (sample : SampleMemory s.mem) :
    StoredRows (initStage rest (n+3) s ready).val.mem (n+3) := by
  constructor
  · intro key inside
    let j : Fin (n+3) := ⟨key,inside⟩
    have write := probabilities_written rest (n+3) s ready (selectedRow n,j,PUnit.unit)
    change (initStage rest (n+3) s ready).val.mem "probabilities" (2*(n+3)+key)=_ at write
    exact write.trans (congrArg (Cell.mk .bf16) (selected_narrow rest n s.mem sample j))
  · intro k
    exact (init_frame rest (n+3) s ready "v" k (by decide)).trans (sample.data k)

#axiomsClean key_loop
#axiomsClean stored_rows
end
end VeriTile.Triton.FP.AttentionBF16Accum
