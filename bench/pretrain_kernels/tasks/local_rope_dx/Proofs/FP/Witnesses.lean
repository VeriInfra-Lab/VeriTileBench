import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.AddCells
namespace VeriTile.Triton.FP.RopeLayout.Gradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 13000000

/-- Retain the results of a dense step without expanding its tensor state. -/
structure DenseResult (rest : Algebra Word) (b : RegionName → Nat) (n : Nat)
    (code : List ComputeStmt) (r : RegionName) (s x : State Word) (word : Fin n → Word) : Prop where
  trace : Trace (model rest) b code s x
  frame : ∀ q i, q ≠ r ∨ n ≤ i → x.mem q i=s.mem q i
  cells : ∀ i : Fin n, x.mem r i.val=Cell.mk .bf16 (word i)

attribute [local irreducible] runOriginal16 in
theorem launchOriginal16 (rest : Algebra Word) (b : RegionName → Nat) (n : Nat)
    (fits : n ≤ 524288) (s : State Word)
    (read0 : 262144≤b "vneg_2")
    (out : n≤b "vslice_backward") :
    ∃ x, DenseResult rest b n (widthOriginal16 n).surfaceBody "vslice_backward" s x
      (fun i => referenceHigh s i.val) := by
  let t := runOriginal16 rest n s
  exact ⟨t.val, ⟨t.property,safeOriginal16 rest n s b read0 fits out⟩,
    frameOriginal16 rest n s, high_cell rest n s⟩

#axiomsClean launchOriginal16

attribute [local irreducible] runOriginal17 in
theorem launchOriginal17 (rest : Algebra Word) (b : RegionName → Nat) (n : Nat)
    (fits : n ≤ 524288) (s : State Word)
    (read0 : 524288≤b "vmul_9")
    (out : n≤b "vslice_backward_1") :
    ∃ x, DenseResult rest b n (widthOriginal17 n).surfaceBody "vslice_backward_1" s x
      (fun i => referenceLow s i.val) := by
  let t := runOriginal17 rest n s
  exact ⟨t.val, ⟨t.property,safeOriginal17 rest n s b read0 fits out⟩,
    frameOriginal17 rest n s, low_cell rest n s⟩

#axiomsClean launchOriginal17

attribute [local irreducible] runOriginal18 in
theorem launchOriginal18 (rest : Algebra Word) (b : RegionName → Nat) (n : Nat)
    (fits : n ≤ 524288) (s : State Word)
    (read0 : 524288≤b "vslice_backward")
    (read1 : 524288≤b "vslice_backward_1")
    (out : n≤b "vadd_2") :
    ∃ x, DenseResult rest b n (widthOriginal18 n).surfaceBody "vadd_2" s x
      (fun i => store16 (bfAdd ((s.mem "vslice_backward" i.val).read .bf16).bf ((s.mem "vslice_backward_1" i.val).read .bf16).bf)) := by
  let t := runOriginal18 rest n s
  exact ⟨t.val, ⟨t.property,safeOriginal18 rest n s b read0 read1 fits out⟩,
    frameOriginal18 rest n s, original_sum18 rest n fits s⟩

#axiomsClean launchOriginal18

attribute [local irreducible] runCandidate15 in
theorem launchCandidate15 (rest : Algebra Word) (b : RegionName → Nat) (n : Nat)
    (fits : n ≤ 524288) (s : State Word)
    (read0 : 524288≤b "candidate_vmul_7")
    (read1 : 262144≤b "candidate_vneg_1")
    (out : n≤b "candidate_vcat_3") :
    ∃ x, DenseResult rest b n (widthCandidate15 n).surfaceBody "candidate_vcat_3" s x
      (fun i => candidateRotation s i.val) := by
  let t := runCandidate15 rest n s
  exact ⟨t.val, ⟨t.property,safeCandidate15 rest n s b read0 read1 fits out⟩,
    frameCandidate15 rest n s, rotation_cell rest n s⟩

#axiomsClean launchCandidate15

attribute [local irreducible] runOriginal20 in
theorem launchOriginal20 (rest : Algebra Word) (b : RegionName → Nat) (n : Nat)
    (fits : n ≤ 524288) (s : State Word)
    (read0 : 524288≤b "vadd_2")
    (read1 : 524288≤b "vmul_10")
    (out : n≤b "vadd_3") :
    ∃ x, DenseResult rest b n (widthOriginal20 n).surfaceBody "vadd_3" s x
      (fun i => store16 (bfAdd ((s.mem "vadd_2" i.val).read .bf16).bf ((s.mem "vmul_10" i.val).read .bf16).bf)) := by
  let t := runOriginal20 rest n s
  exact ⟨t.val, ⟨t.property,safeOriginal20 rest n s b read0 read1 fits out⟩,
    frameOriginal20 rest n s, original_sum20 rest n fits s⟩

#axiomsClean launchOriginal20

attribute [local irreducible] runCandidate17 in
theorem launchCandidate17 (rest : Algebra Word) (b : RegionName → Nat) (n : Nat)
    (fits : n ≤ 524288) (s : State Word)
    (read0 : 524288≤b "candidate_vcat_3")
    (read1 : 524288≤b "candidate_vmul_8")
    (out : n≤b "candidate_vadd_1") :
    ∃ x, DenseResult rest b n (widthCandidate17 n).surfaceBody "candidate_vadd_1" s x
      (fun i => store16 (bfAdd ((s.mem "candidate_vcat_3" i.val).read .bf16).bf ((s.mem "candidate_vmul_8" i.val).read .bf16).bf)) := by
  let t := runCandidate17 rest n s
  exact ⟨t.val, ⟨t.property,safeCandidate17 rest n s b read0 read1 fits out⟩,
    frameCandidate17 rest n s, candidate_sum17 rest n fits s⟩

#axiomsClean launchCandidate17

attribute [local irreducible] runCandidate18 in
theorem launchCandidate18 (rest : Algebra Word) (b : RegionName → Nat) (n : Nat)
    (fits : n ≤ 524288) (s : State Word)
    (read0 : 524288≤b "input0")
    (out : n≤b "candidate_vslice_backward") :
    ∃ x, DenseResult rest b n (widthCandidate18 n).surfaceBody "candidate_vslice_backward" s x
      (fun i => store16 plus16) := by
  let t := runCandidate18 rest n s
  exact ⟨t.val, ⟨t.property,safeCandidate18 rest n s b read0 fits out⟩,
    frameCandidate18 rest n s, candidate_padding rest n s⟩

#axiomsClean launchCandidate18

attribute [local irreducible] runCandidate19 in
theorem launchCandidate19 (rest : Algebra Word) (b : RegionName → Nat) (n : Nat)
    (fits : n ≤ 524288) (s : State Word)
    (read0 : 524288≤b "candidate_vslice_backward")
    (read1 : 524288≤b "candidate_vadd_1")
    (out : n≤b "candidate_vadd_2") :
    ∃ x, DenseResult rest b n (widthCandidate19 n).surfaceBody "candidate_vadd_2" s x
      (fun i => store16 (bfAdd ((s.mem "candidate_vslice_backward" i.val).read .bf16).bf ((s.mem "candidate_vadd_1" i.val).read .bf16).bf)) := by
  let t := runCandidate19 rest n s
  exact ⟨t.val, ⟨t.property,safeCandidate19 rest n s b read0 read1 fits out⟩,
    frameCandidate19 rest n s, candidate_sum19 rest n fits s⟩

#axiomsClean launchCandidate19

end
end VeriTile.Triton.FP.RopeLayout.Gradient
