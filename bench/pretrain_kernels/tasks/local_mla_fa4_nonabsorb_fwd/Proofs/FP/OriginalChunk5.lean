import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalTailBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original52HeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original53HeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original54ScoreLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original55ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original56ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original57ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original58SoftmaxWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def originalScorePorts : List (RegionName × Nat) :=
  [("vadd_6", 262144), ("vbmm", 262144), ("vcat", 131072), ("vcat_1", 16384),
   ("vcat_2", 393216), ("vcat_3", 393216), ("vmasked_fill", 32768), ("vmm_1", 393216),
   ("vmm_3", 524288), ("vmul_19", 262144)]

def OriginalScoreFits (limits : RegionName → Nat) : Prop :=
  ∀ r n, (r,n) ∈ originalScorePorts → n ≤ limits r

def originalScoreWrites : List RegionName :=
  ["vcat_2", "vcat_3", "vbmm", "vmul_19", "vadd_6"]

private theorem original_score_fits (fit : OriginalTailFits b) : OriginalScoreFits b := by
  have covered : originalScorePorts.all (fun p => decide (p ∈ originalTailPorts)) = Bool.true := by
    decide +kernel
  intro r n member
  exact fit r n (of_decide_eq_true (List.all_eq_true.mp covered (r,n) member))

attribute [local irreducible] runOriginal52At model ComputeKernel.surfaceBody in
private theorem tail_step_52_at (rest : Algebra Word) (b : RegionName → Nat) (fit : OriginalScoreFits b)
    (s : State Word) (width : Nat) (fits : width ≤ 393216)
    (mem_vmm_1 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_vcat : MemoryAs s "vcat" 131072 (fun _ => bf plus16))
    : ∃ s52, Trace (model (witnessRest rest)) b (widthOriginal52 width).surfaceBody s s52 ∧
      MemoryAs s52 "vcat_2" width (fun a=>bf (headLane Bool.true (decide (a%192=0)))) ∧
      (∀ (x : RegionName) (off : Nat), x≠"vcat_2" ∨ width≤off → s52.mem x off=s.mem x off) := by
  let primitive := witnessRest rest
  let pack := runOriginal52 primitive width s
  exact ⟨pack.val, ⟨pack.property, safeOriginal52 primitive width s b (fit "vmm_1" 393216 (by decide)) (fit "vcat" 131072 (by decide)) fits (fits.trans (fit "vcat_2" 393216 (by decide)))⟩, stageWordsOriginal52 primitive width s fits mem_vmm_1 mem_vcat, frameOriginal52 primitive width s⟩

#axiomsClean tail_step_52_at

attribute [local irreducible] runOriginal53At model ComputeKernel.surfaceBody in
private theorem tail_step_53_at (rest : Algebra Word) (b : RegionName → Nat) (fit : OriginalScoreFits b)
    (s52 : State Word) (width : Nat) (fits : width ≤ 393216)
    (keep_vmm_3_52 : MemoryAs s52 "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_vcat_1_52 : MemoryAs s52 "vcat_1" 16384 (fun _ => bf plus16))
    : ∃ s53, Trace (model (witnessRest rest)) b (widthOriginal53 width).surfaceBody s52 s53 ∧
      MemoryAs s53 "vcat_3" width (fun a=>bf (headLane Bool.false (decide (a%192=0)))) ∧
      (∀ (x : RegionName) (off : Nat), x≠"vcat_3" ∨ width≤off → s53.mem x off=s52.mem x off) := by
  let primitive := witnessRest rest
  let pack := runOriginal53 primitive width s52
  exact ⟨pack.val, ⟨pack.property, safeOriginal53 primitive width s52 b (fit "vmm_3" 524288 (by decide)) (fit "vcat_1" 16384 (by decide)) fits (fits.trans (fit "vcat_3" 393216 (by decide)))⟩, stageWordsOriginal53 primitive width s52 fits keep_vmm_3_52 keep_vcat_1_52, frameOriginal53 primitive width s52⟩

#axiomsClean tail_step_53_at

attribute [local irreducible] runOriginal55 model ComputeKernel.surfaceBody in
private theorem tail_step_55_at (rest : Algebra Word) (b : RegionName → Nat) (fit : OriginalScoreFits b)
    (s54 : State Word) (width : Nat) (fits : width ≤ 262144)
    (words54 : MemoryAs s54 "vbmm" 262144 (fun _=>bf positiveInf16))
    : ∃ s55, Trace (model (witnessRest rest)) b (widthOriginal55 width).surfaceBody s54 s55 ∧
      MemoryAs s55 "vmul_19" width (fun a=>bf positiveInf16) ∧
      (∀ (x : RegionName) (off : Nat), x≠"vmul_19" ∨ width≤off → s55.mem x off=s54.mem x off) := by
  let primitive := witnessRest rest
  let pack := runOriginal55 primitive width s54
  exact ⟨pack.val, ⟨pack.property, safeOriginal55 primitive width s54 b (fit "vbmm" 262144 (by decide)) fits (fits.trans (fit "vmul_19" 262144 (by decide)))⟩, stageWordsOriginal55 primitive width s54 fits words54, frameOriginal55 primitive width s54⟩

#axiomsClean tail_step_55_at

attribute [local irreducible] runOriginal56 model ComputeKernel.surfaceBody in
private theorem tail_step_56_at (rest : Algebra Word) (b : RegionName → Nat) (fit : OriginalScoreFits b)
    (s55 : State Word) (width : Nat) (fits : width ≤ 262144)
    (words55 : MemoryAs s55 "vmul_19" 262144 (fun a=>bf positiveInf16))
    (keep_vmasked_fill_55 : MemoryAs s55 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    : ∃ s56, Trace (model (witnessRest rest)) b (widthOriginal56 width).surfaceBody s55 s56 ∧
      MemoryAs s56 "vadd_6" width (fun a=>bf positiveInf16) ∧
      (∀ (x : RegionName) (off : Nat), x≠"vadd_6" ∨ width≤off → s56.mem x off=s55.mem x off) := by
  let primitive := witnessRest rest
  let pack := runOriginal56 primitive width s55
  exact ⟨pack.val, ⟨pack.property, safeOriginal56 primitive width s55 b (fit "vmul_19" 262144 (by decide)) (fit "vmasked_fill" 32768 (by decide)) fits (fits.trans (fit "vadd_6" 262144 (by decide)))⟩, stageWordsOriginal56 primitive width s55 fits words55 keep_vmasked_fill_55, frameOriginal56 primitive width s55⟩

#axiomsClean tail_step_56_at

attribute [local irreducible] runOriginal57 model ComputeKernel.surfaceBody in
private theorem tail_step_57_at (rest : Algebra Word) (b : RegionName → Nat) (fit : OriginalTailFits b)
    (s56 : State Word) (width : Nat) (fits : width ≤ 262144)
    (words56 : MemoryAs s56 "vadd_6" 262144 (fun a=>bf positiveInf16))
    : ∃ s57, Trace (model (witnessRest rest)) b (widthOriginal57 width).surfaceBody s56 s57 ∧
      MemoryAs s57 "vto_copy_20" width (fun a=>fp positiveInfinity) ∧
      (∀ (x : RegionName) (off : Nat), x≠"vto_copy_20" ∨ width≤off → s57.mem x off=s56.mem x off) := by
  let primitive := witnessRest rest
  let pack := runOriginal57 primitive width s56
  exact ⟨pack.val, ⟨pack.property, safeOriginal57 primitive width s56 b (fit "vadd_6" 262144 (by decide)) fits (fits.trans (fit "vto_copy_20" 262144 (by decide)))⟩, stageWordsOriginal57 primitive width s56 fits words56, frameOriginal57 primitive width s56⟩

#axiomsClean tail_step_57_at

attribute [local irreducible] runOriginal58 model ComputeKernel.surfaceBody in
private theorem tail_step_58_at (rest : Algebra Word) (b : RegionName → Nat) (fit : OriginalTailFits b)
    (s57 : State Word) (width : Nat) (fits : width ≤ 262144)
    (words57 : MemoryAs s57 "vto_copy_20" 262144 (fun a=>fp positiveInfinity))
    : ∃ s58, Trace (model (witnessRest rest)) b (widthOriginal58 width).surfaceBody s57 s58 ∧
      MemoryAs s58 "vsoftmax" width (fun _=>fp nan32) ∧
      (∀ (x : RegionName) (off : Nat), x≠"vsoftmax" ∨ width≤off → s58.mem x off=s57.mem x off) := by
  let primitive := witnessRest rest
  let pack := runOriginal58 primitive width s57
  exact ⟨pack.val, ⟨pack.property, safeOriginal58 primitive width s57 b (fit "vto_copy_20" 262144 (by decide)) fits (fits.trans (fit "vsoftmax" 262144 (by decide)))⟩, stageWordsOriginal58 rest width s57 fits words57, frameOriginal58 primitive width s57⟩

#axiomsClean tail_step_58_at

theorem original_score_prefix (rest : Algebra Word) (b : RegionName→Nat) (fit : OriginalScoreFits b) (s : State Word)
    (mem_vcat : MemoryAs s "vcat" 131072 (fun _ => bf plus16))
    (mem_vcat_1 : MemoryAs s "vcat_1" 16384 (fun _ => bf plus16))
    (mem_vmasked_fill : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (mem_vmm_1 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_vmm_3 : MemoryAs s "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0))))) :
    ∃ t, Trace (model (witnessRest rest)) b
      (original52.surfaceBody ++ (original53.surfaceBody ++ (original54.surfaceBody ++
        (original55.surfaceBody ++ original56.surfaceBody)))) s t ∧
      MemoryAs t "vadd_6" 262144 (fun _ => bf positiveInf16) ∧
      ∀ (r : RegionName) (i : Nat), r ∉ originalScoreWrites → t.mem r i = s.mem r i := by
  let primitive := witnessRest rest
  obtain ⟨s52, symbolic52, words52, frame52⟩ :=
    tail_step_52_at rest b fit s 393216 (Nat.le_refl _) mem_vmm_1 mem_vcat
  have trace52 : Trace (model primitive) b original52.surfaceBody s s52 :=
    Eq.mp (congrArg (fun body : ComputeKernel => Trace (model primitive) b body.surfaceBody s s52)
      widthOriginal52_exact) symbolic52
  have keep_vcat_1_52 : MemoryAs s52 "vcat_1" 16384 (fun _ => bf plus16) :=
    memory_preserve frame52 (by decide) mem_vcat_1
  have keep_vmasked_fill_52 : MemoryAs s52 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame52 (by decide) mem_vmasked_fill
  have keep_vmm_3_52 : MemoryAs s52 "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame52 (by decide) mem_vmm_3
  obtain ⟨s53, symbolic53, words53, frame53⟩ :=
    tail_step_53_at rest b fit s52 393216 (Nat.le_refl _) keep_vmm_3_52 keep_vcat_1_52
  have trace53 : Trace (model primitive) b original53.surfaceBody s52 s53 :=
    Eq.mp (congrArg (fun body : ComputeKernel => Trace (model primitive) b body.surfaceBody s52 s53)
      widthOriginal53_exact) symbolic53
  have keep_vmasked_fill_53 : MemoryAs s53 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame53 (by decide) keep_vmasked_fill_52
  have keep_vcat_2_53 : MemoryAs s53 "vcat_2" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))) :=
    memory_preserve frame53 (by decide) words52
  obtain ⟨s54, trace54, frame54, words54⟩ := runScoreOriginal54 primitive b s53 keep_vcat_2_53 words53 (fit "vcat_2" 393216 (by decide)) (fit "vcat_3" 393216 (by decide)) (fit "vbmm" 262144 (by decide))
  have keep_vmasked_fill_54 : MemoryAs s54 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame54 (by decide) keep_vmasked_fill_53
  obtain ⟨s55, trace55, words55, frame55⟩ :=
    tail_step_55_at rest b fit s54 262144 (Nat.le_refl _) words54
  rw [widthOriginal55_exact] at trace55
  have keep_vmasked_fill_55 : MemoryAs s55 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) :=
    memory_preserve frame55 (by decide) keep_vmasked_fill_54
  obtain ⟨s56, trace56, words56, frame56⟩ :=
    tail_step_56_at rest b fit s55 262144 (Nat.le_refl _) words55 keep_vmasked_fill_55
  rw [widthOriginal56_exact] at trace56
  refine ⟨s56, trace52.concat (trace53.concat (trace54.concat (trace55.concat trace56))), words56, ?_⟩
  intro r i fresh
  have different (name : RegionName) (listed : name ∈ originalScoreWrites) : r ≠ name :=
    fun equal => fresh (equal.symm ▸ listed)
  calc
    s56.mem r i = s55.mem r i := frame56 r i (Or.inl (different "vadd_6" (by decide)))
    _ = s54.mem r i := frame55 r i (Or.inl (different "vmul_19" (by decide)))
    _ = s53.mem r i := frame54 r i (Or.inl (different "vbmm" (by decide)))
    _ = s52.mem r i := frame53 r i (Or.inl (different "vcat_3" (by decide)))
    _ = s.mem r i := frame52 r i (Or.inl (different "vcat_2" (by decide)))

#axiomsClean original_score_prefix

theorem original_chunk5_with_tail_bounds (rest : Algebra Word) (b : RegionName→Nat) (fit : OriginalTailFits b) (s : State Word)
    (mem_vcat : MemoryAs s "vcat" 131072 (fun _ => bf plus16))
    (mem_vcat_1 : MemoryAs s "vcat_1" 16384 (fun _ => bf plus16))
    (mem_vmasked_fill : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (mem_vmm_1 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_vmm_3 : MemoryAs s "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (mem_vto_copy_6 : MemoryAs s "vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, Trace (model (witnessRest rest)) b
      (original52.surfaceBody ++
      original53.surfaceBody ++
      original54.surfaceBody ++
      original55.surfaceBody ++
      original56.surfaceBody ++
      original57.surfaceBody ++
      original58.surfaceBody) s t ∧
      MemoryAs t "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "vsoftmax" 262144 (fun _=>fp nan32) ∧
      MemoryAs t "vto_copy_6" 524288 (fun i => bf plus16) := by
  obtain ⟨s56, ranScores, words56, frame56⟩ := original_score_prefix rest b (original_score_fits fit) s
    mem_vcat mem_vcat_1 mem_vmasked_fill mem_vmm_1 mem_vmm_3
  have keep_vmm_3_56 : MemoryAs s56 "vmm_3" 524288 (fun a => bf (headLane Bool.false (decide (a%256=0)))) := by
    intro i inside
    exact (frame56 "vmm_3" i (by decide)).trans (mem_vmm_3 i inside)
  have keep_vto_copy_6_56 : MemoryAs s56 "vto_copy_6" 524288 (fun _ => bf plus16) := by
    intro i inside
    exact (frame56 "vto_copy_6" i (by decide)).trans (mem_vto_copy_6 i inside)
  obtain ⟨s57, trace57, words57, frame57⟩ :=
    tail_step_57_at rest b fit s56 262144 (Nat.le_refl _) words56
  rw [widthOriginal57_exact] at trace57
  have keep_vmm_3_57 : MemoryAs s57 "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame57 (by decide) keep_vmm_3_56
  have keep_vto_copy_6_57 : MemoryAs s57 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame57 (by decide) keep_vto_copy_6_56
  obtain ⟨s58, trace58, words58, frame58⟩ :=
    tail_step_58_at rest b fit s57 262144 (Nat.le_refl _) words57
  rw [widthOriginal58_exact] at trace58
  have keep_vmm_3_58 : MemoryAs s58 "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame58 (by decide) keep_vmm_3_57
  have keep_vto_copy_6_58 : MemoryAs s58 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame58 (by decide) keep_vto_copy_6_57
  have ran := ranScores.concat (trace57.concat trace58)
  refine ⟨s58, ?_, keep_vmm_3_58, words58, keep_vto_copy_6_58⟩
  simpa only [List.append_assoc] using ran


theorem original_chunk5 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_vcat : MemoryAs s "vcat" 131072 (fun _ => bf plus16))
    (mem_vcat_1 : MemoryAs s "vcat_1" 16384 (fun _ => bf plus16))
    (mem_vmasked_fill : MemoryAs s "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)))
    (mem_vmm_1 : MemoryAs s "vmm_1" 393216 (fun a=>bf (headLane Bool.true (decide (a%192=0)))))
    (mem_vmm_3 : MemoryAs s "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (mem_vto_copy_6 : MemoryAs s "vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, Trace (model (witnessRest rest)) b
      (original52.surfaceBody ++
      original53.surfaceBody ++
      original54.surfaceBody ++
      original55.surfaceBody ++
      original56.surfaceBody ++
      original57.surfaceBody ++
      original58.surfaceBody) s t ∧
      MemoryAs t "vmm_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "vsoftmax" 262144 (fun _=>fp nan32) ∧
      MemoryAs t "vto_copy_6" 524288 (fun i => bf plus16) :=
  original_chunk5_with_tail_bounds rest b (original_tail_fits fit) s
    mem_vcat mem_vcat_1 mem_vmasked_fill mem_vmm_1 mem_vmm_3 mem_vto_copy_6

#axiomsClean original_chunk5_with_tail_bounds
#axiomsClean original_chunk5

end
end VeriTile.Triton.FP.NonAbsorbWideScore
