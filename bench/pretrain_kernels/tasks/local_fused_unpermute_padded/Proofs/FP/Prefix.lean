import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Flow
import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Flow
import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Scatter
import bench.pretrain_kernels.tasks.local_fused_permute_with_probs.Proofs.FP.SharedRoutes
import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Loop10
import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Loop15
import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Loop18

namespace VeriTile.Triton.FP.FusedUnpermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt store16 store32 plus16 minus16 minus64 castZero negativeInput)
open VeriTile.Triton.FP.PermuteProbabilityPair (model zero32 reduceIndex reduceSum address signedRemainder
  NarrowedWeight WidenedWeight widenedWeight weight16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

open VeriTile.Triton.FP.PermutePair (sample)
open VeriTile.Triton.FP.FusedPermutePair (SignedBF16 stored_bf16 stored_real)
open VeriTile.Triton.FP.PermuteProbabilityPair (Activations RouteWeights originalAt widthOriginal0_exact
  widthOriginal1_exact address_bound)
open VeriTile.Triton.FP.PermuteProbabilityPair.SharedRoutes (RouteCaps setupCode run_route_prefix)

def PositiveScatter (s : State Word) : Prop :=
  ∀ i : Fin 4458496, (s.mem "candidate_vscatter_add" i.val).read .bf16=store16 plus16

theorem routeCaps (b : RegionName→Nat) (c : Caps b) : RouteCaps b :=
  ⟨c.input0,c.parameter0,c.vtopk_value,c.vtopk_index,c.vscatter,c.vsoftmax,c.vscatter_1,c.vto_copy,c.vto_copy_1⟩

theorem execute_original (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) :
    ∃ t, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_fused_unpermute_padded.Kernels.original.surfaceBody sample t ∧
      t.mem "out" 0=Cell.mk .bf16 (store16 minus16) := by
  simpa only [original_source,widthOriginal0_exact,widthOriginal1_exact] using
    originalAt rest 524288 (by decide) b c.input0 c.original_copy c.original_copy c.out

def routingCode : List ComputeStmt :=
  stageCandidate7.surfaceBody ++
  stageCandidate8.surfaceBody ++
  stageCandidate9.surfaceBody ++
  stageCandidate10.surfaceBody ++
  stageCandidate11.surfaceBody ++
  stageCandidate12.surfaceBody ++
  stageCandidate13.surfaceBody ++
  stageCandidate14.surfaceBody ++
  stageCandidate15.surfaceBody ++
  stageCandidate16.surfaceBody ++
  stageCandidate17.surfaceBody ++
  stageCandidate18.surfaceBody ++
  stageCandidate19.surfaceBody ++
  stageCandidate20.surfaceBody ++
  stageCandidate21.surfaceBody ++
  stageCandidate22.surfaceBody

theorem route_tokens (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word)
    (weights : RouteWeights s) (input : Activations s "candidate_vto_copy_1") :
    ∃ t, Trace (model rest) b routingCode s t ∧ RouteWeights t ∧ Activations t "candidate_vto_copy_1" := by
  obtain ⟨s7,t7,f7⟩ := executeDense7 rest b c s
  obtain ⟨s8,t8,f8⟩ := executeDense8 rest b c s7
  obtain ⟨s9,t9,f9⟩ := executeDense9 rest b c s8
  obtain ⟨s10,t10,f10⟩ := executeLoop10 rest s9 b c.vto_copy_4 c.vsum_2
  obtain ⟨s11,t11,f11⟩ := executeDense11 rest b c s10
  obtain ⟨s12,t12,f12⟩ := executeDense12 rest b c s11
  obtain ⟨s13,t13,f13⟩ := executeDense13 rest b c s12
  obtain ⟨s14,t14,f14⟩ := executeDense14 rest b c s13
  obtain ⟨s15,t15,f15⟩ := executeLoop15 rest s14 b c.vmul c.vcumsum
  obtain ⟨s16,t16,f16⟩ := executeDense16 rest b c s15
  obtain ⟨s17,t17,f17⟩ := executeDense17 rest b c s16
  obtain ⟨s18,t18,f18⟩ := executeLoop18 rest s17 b c.vto_copy_5 c.vcumsum_1
  obtain ⟨s19,t19,f19⟩ := executeDense19 rest b c s18
  obtain ⟨s20,t20,f20⟩ := executeDense20 rest b c s19
  obtain ⟨s21,t21,f21⟩ := executeDense21 rest b c s20
  obtain ⟨s22,t22,f22⟩ := executeDense22 rest b c s21
  have kept (r : RegionName) (i : Nat)
      (keep : r="candidate_vto_copy" ∨ r="candidate_vto_copy_1") : s22.mem r i=s.mem r i := by
    have away (q : RegionName) (a : q≠"candidate_vto_copy") (b : q≠"candidate_vto_copy_1") : r≠q := by
      rcases keep with rfl|rfl
      · exact Ne.symm a
      · exact Ne.symm b
    rw [f22 r i (away "candidate_vwhere_1" (by decide) (by decide))]
    rw [f21 r i (away "candidate_vwhere" (by decide) (by decide))]
    rw [f20 r i (away "candidate_vadd_1" (by decide) (by decide))]
    rw [f19 r i (away "candidate_vsub_2" (by decide) (by decide))]
    rw [f18 r i (Or.inl (away "candidate_vcumsum_1" (by decide) (by decide)))]
    rw [f17 r i (away "candidate_vto_copy_5" (by decide) (by decide))]
    rw [f16 r i (away "candidate_vsub_1" (by decide) (by decide))]
    rw [f15 r i (Or.inl (away "candidate_vcumsum" (by decide) (by decide)))]
    rw [f14 r i (away "candidate_vmul" (by decide) (by decide))]
    rw [f13 r i (away "candidate_vfloor_divide" (by decide) (by decide))]
    rw [f12 r i (away "candidate_vsub" (by decide) (by decide))]
    rw [f11 r i (away "candidate_vadd" (by decide) (by decide))]
    rw [f10 r i (Or.inl (away "candidate_vsum_2" (by decide) (by decide)))]
    rw [f9 r i (away "candidate_vto_copy_4" (by decide) (by decide))]
    rw [f8 r i (away "candidate_vto_copy_3" (by decide) (by decide))]
    rw [f7 r i (away "candidate_vto_copy_2" (by decide) (by decide))]
  refine ⟨s22,t7.concat (t8.concat (t9.concat (t10.concat (t11.concat (t12.concat (t13.concat (t14.concat (t15.concat (t16.concat (t17.concat (t18.concat (t19.concat (t20.concat (t21.concat (t22))))))))))))))),?_,?_⟩
  · intro i
    rw [kept "candidate_vto_copy" i.val (Or.inl rfl)]
    exact weights i
  · intro i
    rw [kept "candidate_vto_copy_1" i.val (Or.inr rfl)]
    exact input i

attribute [local irreducible] runCandidate23 in
theorem maskAt (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (capMask : 32768≤b "candidate_vto_copy_3") (capInput : 524288≤b "candidate_vto_copy_1")
    (dest : n≤b "candidate_vwhere_2") (w : RouteWeights s) (x : Activations s "candidate_vto_copy_1") :
    ∃ t, Trace (model rest) b (widthCandidate23 n).surfaceBody s t ∧ RouteWeights t ∧
      ∀ i : Fin n, SignedBF16 ((t.mem "candidate_vwhere_2" i.val).read .bf16) := by
  let t := runCandidate23 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate23 rest n s b capMask capInput dest⟩,?_,?_⟩
  · intro i
    rw [frameCandidate23 rest n s "candidate_vto_copy" i.val (Or.inl (by decide))]
    exact w i
  · intro i
    have fits : i.val/262144%256*2048+i.val%2048<524288 := by omega
    exact readCandidate23 rest n s i (x ⟨_,fits⟩)

theorem mask_tokens (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word)
    (w : RouteWeights s) (x : Activations s "candidate_vto_copy_1") :
    ∃ t, Trace (model rest) b stageCandidate23.surfaceBody s t ∧ RouteWeights t ∧
      ∀ i : Fin 67108864, SignedBF16 ((t.mem "candidate_vwhere_2" i.val).read .bf16) := by
  simpa only [widthCandidate23_exact] using maskAt rest b s 67108864 c.vto_copy_3 c.vto_copy_1 c.vwhere_2 w x

theorem scatter_tokens (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word)
    (w : RouteWeights s) (x : ∀ i : Fin 67108864, SignedBF16 ((s.mem "candidate_vwhere_2" i.val).read .bf16)) :
    ∃ t, Trace (model rest) b stageCandidate24.surfaceBody s t ∧ RouteWeights t ∧ PositiveScatter t := by
  obtain ⟨t,trace,observed,kept⟩ := scatter24Execution rest s b c.vwhere_1 c.vwhere_2 x c.vscatter_add
  refine ⟨t,trace,?_,fun i=>stored_bf16 (observed i)⟩
  intro i
  rw [kept "candidate_vto_copy" i.val (by decide)]
  exact w i

def filterCode : List ComputeStmt := stageCandidate25.surfaceBody ++ stageCandidate26.surfaceBody

theorem filter_indices (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word)
    (w : RouteWeights s) (x : PositiveScatter s) :
    ∃ t, Trace (model rest) b filterCode s t ∧ RouteWeights t ∧ PositiveScatter t := by
  obtain ⟨s0,t0,f0⟩ := executeDense25 rest b c s
  obtain ⟨s1,t1,f1⟩ := executeDense26 rest b c s0
  refine ⟨s1,t0.concat t1,?_,?_⟩
  · intro i
    rw [f1 "candidate_vto_copy" i.val (by decide),f0 "candidate_vto_copy" i.val (by decide)]
    exact w i
  · intro i
    rw [f1 "candidate_vscatter_add" i.val (by decide),f0 "candidate_vscatter_add" i.val (by decide)]
    exact x i

#axiomsClean execute_original
#axiomsClean scatter_tokens
#axiomsClean route_tokens
end
end VeriTile.Triton.FP.FusedUnpermutePair
