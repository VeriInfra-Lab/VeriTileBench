import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Scatter
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Flow

namespace VeriTile.Triton.FP.FusedPermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 plus16 negativeInput sample initialWord)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 address address_bound)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 17000000


def earlyCode : List ComputeStmt :=
  stageCandidate0.surfaceBody ++ stageCandidate1.surfaceBody ++ stageCandidate2.surfaceBody

theorem prepare_indices (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) :
    ∃ out, Trace (model rest) b earlyCode sample out ∧ SourceZero out := by
  obtain ⟨s0,t0,f0⟩ := executeRank0 rest sample b c.parameter0 c.vtopk_value
  obtain ⟨s1,t1,f1⟩ := executeRank1 rest s0 b c.parameter0 c.vtopk_index
  obtain ⟨s2,t2,f2⟩ := executeLoop2 rest s1 b c.vtopk_index c.vscatter
  refine ⟨s2,t0.concat (t1.concat t2),?_⟩
  intro i
  rw [f2 "input0" i (Or.inl (by decide)),f1 "input0" i (Or.inl (by decide)),f0 "input0" i (Or.inl (by decide))]
  exact initialWord i

attribute [local irreducible] runCandidate3 in
theorem copyAt (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (cap : 524288≤b "input0") (dest : n≤b "candidate_vto_copy_1") (input : SourceZero s) :
    ∃ t, Trace (model rest) b (widthCandidate3 n).surfaceBody s t ∧
      ∀ i : Fin n, (t.mem "candidate_vto_copy_1" i.val).read .bf16=store16 minus16 := by
  let t := runCandidate3 rest n s
  exact ⟨t.val,⟨t.property,safeCandidate3 rest n s b cap dest⟩,
    fun i=>stored_bf16 (readCandidate3 rest n s i (input _))⟩

theorem copy_input (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word)
    (input : SourceZero s) :
    ∃ t, Trace (model rest) b stageCandidate3.surfaceBody s t ∧ NegativeActivations t := by
  simpa only [NegativeActivations,widthCandidate3_exact] using copyAt rest b s 524288 c.input0 c.vto_copy_1 input

def routeCode : List ComputeStmt :=
  stageCandidate4.surfaceBody ++
  stageCandidate5.surfaceBody ++
  stageCandidate6.surfaceBody ++
  stageCandidate7.surfaceBody ++
  stageCandidate8.surfaceBody ++
  stageCandidate9.surfaceBody ++
  stageCandidate10.surfaceBody ++
  stageCandidate11.surfaceBody ++
  stageCandidate12.surfaceBody ++
  stageCandidate13.surfaceBody ++
  stageCandidate14.surfaceBody ++
  stageCandidate15.surfaceBody

theorem route_tokens (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word)
    (input : NegativeActivations s) :
    ∃ t, Trace (model rest) b routeCode s t ∧ NegativeActivations t := by
  obtain ⟨s4,t4,f4⟩ := executeDense4 rest b c s
  obtain ⟨s5,t5,f5⟩ := executeDense5 rest b c s4
  obtain ⟨s6,t6,f6⟩ := executeDense6 rest b c s5
  obtain ⟨s7,t7,f7⟩ := executeLoop7 rest s6 b c.vto_copy_4 c.vsum_2
  obtain ⟨s8,t8,f8⟩ := executeLoop8 rest s7 b c.vsum_2 c.vcumsum
  obtain ⟨s9,t9,f9⟩ := executeDense9 rest b c s8
  obtain ⟨s10,t10,f10⟩ := executeDense10 rest b c s9
  obtain ⟨s11,t11,f11⟩ := executeLoop11 rest s10 b c.vto_copy_5 c.vcumsum_1
  obtain ⟨s12,t12,f12⟩ := executeDense12 rest b c s11
  obtain ⟨s13,t13,f13⟩ := executeDense13 rest b c s12
  obtain ⟨s14,t14,f14⟩ := executeDense14 rest b c s13
  obtain ⟨s15,t15,f15⟩ := executeDense15 rest b c s14
  refine ⟨s15,t4.concat (t5.concat (t6.concat (t7.concat (t8.concat (t9.concat (t10.concat (t11.concat (t12.concat (t13.concat (t14.concat (t15))))))))))),?_⟩
  intro i
  rw [f15 "candidate_vto_copy_1" i.val (by decide)]
  rw [f14 "candidate_vto_copy_1" i.val (by decide)]
  rw [f13 "candidate_vto_copy_1" i.val (by decide)]
  rw [f12 "candidate_vto_copy_1" i.val (by decide)]
  rw [f11 "candidate_vto_copy_1" i.val (Or.inl (by decide))]
  rw [f10 "candidate_vto_copy_1" i.val (by decide)]
  rw [f9 "candidate_vto_copy_1" i.val (by decide)]
  rw [f8 "candidate_vto_copy_1" i.val (Or.inl (by decide))]
  rw [f7 "candidate_vto_copy_1" i.val (Or.inl (by decide))]
  rw [f6 "candidate_vto_copy_1" i.val (by decide)]
  rw [f5 "candidate_vto_copy_1" i.val (by decide)]
  rw [f4 "candidate_vto_copy_1" i.val (by decide)]
  exact input i

attribute [local irreducible] runCandidate16 in
theorem maskAt (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (capMask : 32768≤b "candidate_vto_copy_3") (capInput : 524288≤b "candidate_vto_copy_1")
    (dest : n≤b "candidate_vwhere_2") (input : NegativeActivations s) :
    ∃ t, Trace (model rest) b (widthCandidate16 n).surfaceBody s t ∧
      ∀ i : Fin n, SignedBF16 ((t.mem "candidate_vwhere_2" i.val).read .bf16) := by
  let t := runCandidate16 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate16 rest n s b capMask capInput dest⟩,?_⟩
  intro i
  have fits : i.val/262144%256*2048+i.val%2048<524288 := by omega
  exact readCandidate16 rest n s i (input ⟨_,fits⟩)

theorem mask_tokens (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word)
    (input : NegativeActivations s) :
    ∃ t, Trace (model rest) b stageCandidate16.surfaceBody s t ∧ SignedActivations t := by
  simpa only [SignedActivations,widthCandidate16_exact] using
    maskAt rest b s 67108864 c.vto_copy_3 c.vto_copy_1 c.vwhere_2 input

theorem scatter_tokens (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word)
    (input : SignedActivations s) :
    ∃ t, Trace (model rest) b stageCandidate17.surfaceBody s t ∧ PositiveScatter t := by
  obtain ⟨t,trace,read⟩ := scatter17Execution rest s b c.vwhere_1 c.vwhere_2 input c.vscatter_add
  exact ⟨t,trace,fun i=>stored_bf16 (read i)⟩

attribute [local irreducible] runOriginal0 runOriginal1 in
theorem originalAt (rest : Algebra Word) (b : RegionName→Nat) (n : Nat) (positive : 0<n)
    (source : 524288≤b "input0") (copyRead : 524288≤b "vto_copy_1")
    (copyWrite : n≤b "vto_copy_1") (dest : n≤b "out") :
    ∃ t, Trace (model rest) b ((widthOriginal0 n).surfaceBody ++ (widthOriginal1 n).surfaceBody) sample t ∧
      t.mem "out" 0=Cell.mk .bf16 (store16 minus16) := by
  let copied := runOriginal0 rest n sample
  let out := runOriginal1 rest n copied.val
  let zero : Fin n := ⟨0,positive⟩
  have first : Trace (model rest) b (widthOriginal0 n).surfaceBody sample copied.val :=
    ⟨copied.property,safeOriginal0 rest n sample b source copyWrite⟩
  have last : Trace (model rest) b (widthOriginal1 n).surfaceBody copied.val out.val :=
    ⟨out.property,safeOriginal1 rest n copied.val b copyRead dest⟩
  have atZero : address 256 2048 zero.val=0 := by simp [address, zero]
  have word : (copied.val.mem "vto_copy_1" (address 256 2048 zero.val)).read .bf16=store16 minus16 := by
    rw [atZero]
    exact stored_bf16 (readOriginal0 rest n sample zero (initialWord _))
  exact ⟨out.val,first.concat last,readOriginal1 rest n copied.val zero _ word⟩

theorem execute_original (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) :
    ∃ t, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_fused_permute.Kernels.original.surfaceBody sample t ∧
      t.mem "out" 0=Cell.mk .bf16 (store16 minus16) := by
  simpa only [original_source,widthOriginal0_exact,widthOriginal1_exact] using
    originalAt rest b 524288 (by decide) c.input0 c.original_copy c.original_copy c.out

#axiomsClean execute_original
#axiomsClean mask_tokens
#axiomsClean route_tokens
#axiomsClean scatter_tokens
end
end VeriTile.Triton.FP.FusedPermutePair
