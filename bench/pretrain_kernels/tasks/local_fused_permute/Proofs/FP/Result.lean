import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Prefix

namespace VeriTile.Triton.FP.FusedPermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 plus16 negativeInput sample initialWord)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 address address_bound)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 17000000


def filterCode : List ComputeStmt := stageCandidate18.surfaceBody ++ stageCandidate19.surfaceBody

theorem filter_indices (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word)
    (input : PositiveScatter s) : ∃ t, Trace (model rest) b filterCode s t ∧ PositiveScatter t := by
  obtain ⟨s18,t18,f18⟩ := executeDense18 rest b c s
  obtain ⟨s19,t19,f19⟩ := executeDense19 rest b c s18
  refine ⟨s19,t18.concat t19,?_⟩
  intro i
  rw [f19 "candidate_vscatter_add" i.val (by decide),f18 "candidate_vscatter_add" i.val (by decide)]
  exact input i

def Gathered (s : State Word) : Prop :=
  ∀ i : Fin 67108864, (s.mem "candidate_vindex" i.val).read .bf16=store16 plus16

attribute [local irreducible] runCandidate20 in
theorem projection20At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 32768≤b "candidate_vclamp_min") (src1 : 526336≤b "candidate_vscatter_add") (out : n≤b "candidate_vindex") (input : PositiveScatter s) :
    ∃ t, Trace (model rest) b (widthCandidate20 n).surfaceBody s t ∧
      ∀ i : Fin n, (t.mem "candidate_vindex" i.val).read .bf16=store16 plus16 := by
  let t := runCandidate20 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate20 rest n s b src0 src1 out⟩,?_⟩
  intro i
  exact stored_bf16 (readCandidate20 rest n s i (input ⟨_,scatterIndex_bound s i.val⟩))

theorem projection20 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) (input : PositiveScatter s) :
    ∃ t, Trace (model rest) b stageCandidate20.surfaceBody s t ∧ Gathered t := by
  simpa only [Gathered,widthCandidate20_exact] using
    projection20At rest b s 67108864 c.vclamp_min c.vscatter_add c.vindex input

def Widened (s : State Word) : Prop :=
  ∀ i : Fin 67108864, (s.mem "candidate_vto_copy_6" i.val).read .real=store32 zero32

attribute [local irreducible] runCandidate21 in
theorem projection21At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 67108864≤b "candidate_vindex") (out : n≤b "candidate_vto_copy_6") (input : Gathered s) :
    ∃ t, Trace (model rest) b (widthCandidate21 n).surfaceBody s t ∧
      ∀ i : Fin n, (t.mem "candidate_vto_copy_6" i.val).read .real=store32 zero32 := by
  let t := runCandidate21 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate21 rest n s b src0 out⟩,?_⟩
  intro i
  exact stored_real (readCandidate21 rest n s i (input ⟨_,dataIndex_bound i.val⟩))

theorem projection21 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) (input : Gathered s) :
    ∃ t, Trace (model rest) b stageCandidate21.surfaceBody s t ∧ Widened t := by
  simpa only [Widened,widthCandidate21_exact] using
    projection21At rest b s 67108864 c.vindex c.vto_copy_6 input

def Masked (s : State Word) : Prop :=
  ∀ i : Fin 67108864, (s.mem "candidate_vwhere_3" i.val).read .real=store32 zero32

attribute [local irreducible] runCandidate22 in
theorem projection22At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 32768≤b "candidate_vge") (src1 : 67108864≤b "candidate_vto_copy_6") (out : n≤b "candidate_vwhere_3") (input : Widened s) :
    ∃ t, Trace (model rest) b (widthCandidate22 n).surfaceBody s t ∧
      ∀ i : Fin n, (t.mem "candidate_vwhere_3" i.val).read .real=store32 zero32 := by
  let t := runCandidate22 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate22 rest n s b src0 src1 out⟩,?_⟩
  intro i
  exact stored_real (readCandidate22 rest n s i (input ⟨_,dataIndex_bound i.val⟩))

theorem projection22 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) (input : Widened s) :
    ∃ t, Trace (model rest) b stageCandidate22.surfaceBody s t ∧ Masked t := by
  simpa only [Masked,widthCandidate22_exact] using
    projection22At rest b s 67108864 c.vge c.vto_copy_6 c.vwhere_3 input

def Reduced (s : State Word) : Prop :=
  ∀ i : Fin 524288, (s.mem "candidate_vsum_3" i.val).read .real=store32 zero32

attribute [local irreducible] runCandidate23 in
theorem projection23At (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat)
    (src0 : 67108864≤b "candidate_vwhere_3") (out : n≤b "candidate_vsum_3") (input : Masked s) :
    ∃ t, Trace (model rest) b (widthCandidate23 n).surfaceBody s t ∧
      ∀ i : Fin n, (t.mem "candidate_vsum_3" i.val).read .real=store32 zero32 := by
  let t := runCandidate23 rest n s
  refine ⟨t.val,⟨t.property,safeCandidate23 rest n s b src0 out⟩,?_⟩
  intro i
  exact stored_real (readCandidate23 rest n s i (fun j=>input ⟨_,reduceAddress_bound i.val j.val j.isLt⟩))

theorem projection23 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) (input : Masked s) :
    ∃ t, Trace (model rest) b stageCandidate23.surfaceBody s t ∧ Reduced t := by
  simpa only [Reduced,widthCandidate23_exact] using
    projection23At rest b s 524288 c.vwhere_3 c.vsum_3 input


def returnCode : List ComputeStmt := stageCandidate24.surfaceBody ++ stageCandidate25.surfaceBody

attribute [local irreducible] runCandidate24 runCandidate25 in
theorem returnAt (rest : Algebra Word) (b : RegionName→Nat) (s : State Word) (n : Nat) (positive : 0<n)
    (src : 524288≤b "candidate_vsum_3") (scratchRead : 524288≤b "candidate_vto_copy_7")
    (scratchWrite : n≤b "candidate_vto_copy_7") (dest : n≤b "out") (input : Reduced s) :
    ∃ t, Trace (model rest) b ((widthCandidate24 n).surfaceBody ++ (widthCandidate25 n).surfaceBody) s t ∧
      t.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  let middle := runCandidate24 rest n s
  let out := runCandidate25 rest n middle.val
  let zero : Fin n := ⟨0,positive⟩
  have first : Trace (model rest) b (widthCandidate24 n).surfaceBody s middle.val :=
    ⟨middle.property,safeCandidate24 rest n s b src scratchWrite⟩
  have last : Trace (model rest) b (widthCandidate25 n).surfaceBody middle.val out.val :=
    ⟨out.property,safeCandidate25 rest n middle.val b scratchRead dest⟩
  have atZero : address 256 2048 zero.val=0 := by simp [address, zero]
  have origin : (s.mem "candidate_vsum_3" (address 256 2048 zero.val)).read .real=store32 zero32 := by
    rw [atZero]
    exact input ⟨0,by decide⟩
  have word : (middle.val.mem "candidate_vto_copy_7" (address 256 2048 zero.val)).read .bf16=store16 plus16 := by
    rw [atZero]
    exact stored_bf16 (readCandidate24 rest n s zero origin)
  exact ⟨out.val,first.concat last,readCandidate25 rest n middle.val zero word⟩

theorem return_word (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) (input : Reduced s) :
    ∃ t, Trace (model rest) b returnCode s t ∧ t.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  simpa only [returnCode,widthCandidate24_exact,widthCandidate25_exact] using
    returnAt rest b s 524288 (by decide) c.vsum_3 c.vto_copy_7 c.vto_copy_7 c.out input

attribute [local irreducible] ComputeKernel.surfaceBody in
theorem execute_candidate (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) :
    ∃ t, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_fused_permute.Kernels.candidate.surfaceBody sample t ∧
      t.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  obtain ⟨s0,t0,p0⟩ := prepare_indices rest b c
  obtain ⟨s1,t1,p1⟩ := copy_input rest b c s0 p0
  obtain ⟨s2,t2,p2⟩ := route_tokens rest b c s1 p1
  obtain ⟨s3,t3,p3⟩ := mask_tokens rest b c s2 p2
  obtain ⟨s4,t4,p4⟩ := scatter_tokens rest b c s3 p3
  obtain ⟨s5,t5,p5⟩ := filter_indices rest b c s4 p4
  obtain ⟨s6,t6,p6⟩ := projection20 rest b c s5 p5
  obtain ⟨s7,t7,p7⟩ := projection21 rest b c s6 p6
  obtain ⟨s8,t8,p8⟩ := projection22 rest b c s7 p7
  obtain ⟨s9,t9,p9⟩ := projection23 rest b c s8 p8
  obtain ⟨out,t10,p10⟩ := return_word rest b c s9 p9
  refine ⟨out,?_,p10⟩
  have trace := t0.concat (t1.concat (t2.concat (t3.concat (t4.concat (t5.concat (t6.concat (t7.concat (t8.concat (t9.concat (t10))))))))))
  simpa only [candidate_source,earlyCode,routeCode,filterCode,returnCode,List.append_assoc] using trace

#axiomsClean execute_candidate
end
end VeriTile.Triton.FP.FusedPermutePair
