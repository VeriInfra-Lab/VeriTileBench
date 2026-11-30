import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.Execution
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.LaunchOriginal14
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.LaunchOriginal15
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.LaunchOriginal16
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.LaunchOriginal17
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.LaunchOriginal18
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.LaunchOriginal19
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.LaunchOriginal20
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.LaunchOriginal21
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.LaunchCandidate13
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.LaunchCandidate14
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.LaunchCandidate15
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.LaunchCandidate16
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.LaunchCandidate17
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.LaunchCandidate18
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.LaunchCandidate19
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.LaunchCandidate20
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.TrigExecution
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open Forward (TailNeeds Exterior)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false

private theorem read_mapped {s t : State Word} {r q : RegionName} {i j : Nat}
    (same : s.mem r i=t.mem q j) : bfRead s r i=bfRead t q j :=
  congrArg (fun c : Cell Word=>(c.read .bf16).bf) same

private theorem frame_bf {s t : State Word} {r : RegionName} {j : Nat}
    (same : s.mem r j=t.mem r j) : bfRead s r j=bfRead t r j := read_mapped same

def tailOriginalCode :=
  original14.surfaceBody ++
  original15.surfaceBody ++
  original16.surfaceBody ++
  original17.surfaceBody ++
  original18.surfaceBody ++
  original19.surfaceBody ++
  original20.surfaceBody ++
  original21.surfaceBody

def tailCandidateCode :=
  candidate13.surfaceBody ++
  candidate14.surfaceBody ++
  candidate15.surfaceBody ++
  candidate16.surfaceBody ++
  candidate17.surfaceBody ++
  candidate18.surfaceBody ++
  candidate19.surfaceBody ++
  candidate20.surfaceBody

def originalWrites : TailNeeds := [
  ("vto_copy",64),
  ("vdiv",64),
  ("vpow_1",64),
  ("vreciprocal",64),
  ("vmul",64),
  ("vto_copy_2",128),
  ("vbmm",8192),
  ("vcat_1",16384),
  ("vcos",16384),
  ("vmul_3",16384),
  ("vsin",16384),
  ("vmul_4",16384),
  ("vto_copy_3",16384),
  ("vto_copy_4",16384),
  ("vmul_5",262144),
  ("vmul_6",262144),
  ("vsub",262144),
  ("vmul_7",262144),
  ("vmul_8",262144),
  ("vadd",262144),
  ("vcat_2",524288),
  ("out",524288)]

def candidateWrites : TailNeeds := [
  ("candidate_vto_copy",64),
  ("candidate_vdiv",64),
  ("candidate_vpow_1",64),
  ("candidate_vreciprocal",64),
  ("candidate_vmul",64),
  ("candidate_vmul_1",8192),
  ("candidate_vcat",128),
  ("candidate_vcos",16384),
  ("candidate_vmul_3",16384),
  ("candidate_vsin",16384),
  ("candidate_vmul_4",16384),
  ("candidate_vto_copy_2",16384),
  ("candidate_vto_copy_3",16384),
  ("candidate_vmul_5",524288),
  ("candidate_vneg",262144),
  ("candidate_vstack",524288),
  ("candidate_vmul_6",524288),
  ("candidate_vadd",524288),
  ("candidate_vcat_1",524288),
  ("candidate_vindex",524288),
  ("out",524288)]

def needs : TailNeeds := [
  (("input0" : RegionName), 524288),
  (("out" : RegionName), 524288),
  (("vto_copy" : RegionName), 64),
  (("vdiv" : RegionName), 64),
  (("vpow_1" : RegionName), 64),
  (("vreciprocal" : RegionName), 64),
  (("vmul" : RegionName), 64),
  (("vto_copy_2" : RegionName), 128),
  (("vbmm" : RegionName), 8192),
  (("vcat_1" : RegionName), 16384),
  (("vcos" : RegionName), 16384),
  (("vmul_3" : RegionName), 16384),
  (("vsin" : RegionName), 16384),
  (("vmul_4" : RegionName), 16384),
  (("vto_copy_3" : RegionName), 16384),
  (("vto_copy_4" : RegionName), 16384),
  (("vmul_5" : RegionName), 262144),
  (("vmul_6" : RegionName), 262144),
  (("vsub" : RegionName), 262144),
  (("vmul_7" : RegionName), 262144),
  (("vmul_8" : RegionName), 262144),
  (("vadd" : RegionName), 262144),
  (("vcat_2" : RegionName), 524288),
  (("candidate_vto_copy" : RegionName), 64),
  (("candidate_vdiv" : RegionName), 64),
  (("candidate_vpow_1" : RegionName), 64),
  (("candidate_vreciprocal" : RegionName), 64),
  (("candidate_vmul" : RegionName), 64),
  (("candidate_vmul_1" : RegionName), 8192),
  (("candidate_vcat" : RegionName), 128),
  (("candidate_vcos" : RegionName), 16384),
  (("candidate_vmul_3" : RegionName), 16384),
  (("candidate_vsin" : RegionName), 16384),
  (("candidate_vmul_4" : RegionName), 16384),
  (("candidate_vto_copy_2" : RegionName), 16384),
  (("candidate_vto_copy_3" : RegionName), 16384),
  (("candidate_vmul_5" : RegionName), 524288),
  (("candidate_vneg" : RegionName), 262144),
  (("candidate_vstack" : RegionName), 524288),
  (("candidate_vmul_6" : RegionName), 524288),
  (("candidate_vadd" : RegionName), 524288),
  (("candidate_vcat_1" : RegionName), 524288),
  (("candidate_vindex" : RegionName), 524288)]

structure TailExecution (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word) : Prop where
  originalTrace : Trace (PairModel rest) b tailOriginalCode s x
  candidateTrace : Trace (PairModel rest) b tailCandidateCode t y
  same : ∀ (i : HalfCoordinate) (high : Bool),
    x.mem "out" (inputLayout (outputLane i high))=y.mem "out" (inputLayout (outputLane i high))
  originalFrame : ∀ r j, Exterior originalWrites r j → x.mem r j=s.mem r j
  candidateFrame : ∀ r j, Exterior candidateWrites r j → y.mem r j=t.mem r j

theorem tail (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word)
    (caps : TailNeeds.Fits needs b) (inputs : ∀ j, j<524288 → s.mem "input0" j=t.mem "input0" j)
    (cos : FlatPhaseAgree "vto_copy_3" "candidate_vto_copy_2" s t)
    (sin : FlatPhaseAgree "vto_copy_4" "candidate_vto_copy_3" s t)
    (permutation : CorrectPermutation t) :
    ∃ x y, TailExecution rest b s t x y := by
  obtain ⟨a14,left14⟩ := launchOriginal14 rest b s
    (caps ("input0",524288) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("vto_copy_3",16384) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("vmul_5",262144) (by simp [needs,originalWrites,candidateWrites]))
  obtain ⟨a15,left15⟩ := launchOriginal15 rest b a14
    (caps ("input0",524288) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("vto_copy_4",16384) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("vmul_6",262144) (by simp [needs,originalWrites,candidateWrites]))
  obtain ⟨a16,left16⟩ := launchOriginal16 rest b a15
    (caps ("vmul_5",262144) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("vmul_6",262144) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("vsub",262144) (by simp [needs,originalWrites,candidateWrites]))
  obtain ⟨a17,left17⟩ := launchOriginal17 rest b a16
    (caps ("input0",524288) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("vto_copy_3",16384) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("vmul_7",262144) (by simp [needs,originalWrites,candidateWrites]))
  obtain ⟨a18,left18⟩ := launchOriginal18 rest b a17
    (caps ("input0",524288) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("vto_copy_4",16384) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("vmul_8",262144) (by simp [needs,originalWrites,candidateWrites]))
  obtain ⟨a19,left19⟩ := launchOriginal19 rest b a18
    (caps ("vmul_7",262144) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("vmul_8",262144) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("vadd",262144) (by simp [needs,originalWrites,candidateWrites]))
  obtain ⟨a20,left20⟩ := launchOriginal20 rest b a19
    (caps ("vsub",262144) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("vadd",262144) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("vcat_2",524288) (by simp [needs,originalWrites,candidateWrites]))
  obtain ⟨a21,left21⟩ := launchOriginal21 rest b a20
    (caps ("vcat_2",524288) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("out",524288) (by simp [needs,originalWrites,candidateWrites]))
  obtain ⟨b13,right13⟩ := launchCandidate13 rest b t
    (caps ("input0",524288) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("candidate_vto_copy_2",16384) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("candidate_vmul_5",524288) (by simp [needs,originalWrites,candidateWrites]))
  obtain ⟨b14,right14⟩ := launchCandidate14 rest b b13
    (caps ("input0",524288) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("candidate_vneg",262144) (by simp [needs,originalWrites,candidateWrites]))
  obtain ⟨b15,right15⟩ := launchCandidate15 rest b b14
    (caps ("candidate_vneg",262144) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("input0",524288) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("candidate_vstack",524288) (by simp [needs,originalWrites,candidateWrites]))
  obtain ⟨b16,right16⟩ := launchCandidate16 rest b b15
    (caps ("candidate_vstack",524288) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("candidate_vto_copy_3",16384) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("candidate_vmul_6",524288) (by simp [needs,originalWrites,candidateWrites]))
  obtain ⟨b17,right17⟩ := launchCandidate17 rest b b16
    (caps ("candidate_vmul_5",524288) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("candidate_vmul_6",524288) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("candidate_vadd",524288) (by simp [needs,originalWrites,candidateWrites]))
  obtain ⟨b18,right18⟩ := launchCandidate18 rest b b17
    (caps ("candidate_vadd",524288) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("input0",524288) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("candidate_vcat_1",524288) (by simp [needs,originalWrites,candidateWrites]))
  have currentPerm : CorrectPermutation b18 := by
    intro j fit
    rw [right18.frame "candidate_vcat" j (Or.inl (by decide)),
      right17.frame "candidate_vcat" j (Or.inl (by decide)),
      right16.frame "candidate_vcat" j (Or.inl (by decide)),
      right15.frame "candidate_vcat" j (Or.inl (by decide)),
      right14.frame "candidate_vcat" j (Or.inl (by decide)),
      right13.frame "candidate_vcat" j (Or.inl (by decide))]
    exact permutation j fit
  obtain ⟨b19,right19⟩ := launchCandidate19 rest b b18
    (caps ("candidate_vcat_1",524288) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("candidate_vcat",128) (by simp [needs,originalWrites,candidateWrites]))
    currentPerm
    (caps ("candidate_vindex",524288) (by simp [needs,originalWrites,candidateWrites]))
  obtain ⟨b20,right20⟩ := launchCandidate20 rest b b19
    (caps ("candidate_vindex",524288) (by simp [needs,originalWrites,candidateWrites]))
    (caps ("out",524288) (by simp [needs,originalWrites,candidateWrites]))
  refine ⟨a21,b20,?_,?_,?_,?_,?_⟩
  · exact left14.trace.concat (left15.trace.concat (left16.trace.concat (left17.trace.concat (left18.trace.concat (left19.trace.concat (left20.trace.concat (left21.trace)))))))
  · exact right13.trace.concat (right14.trace.concat (right15.trace.concat (right16.trace.concat (right17.trace.concat (right18.trace.concat (right19.trace.concat (right20.trace)))))))
  · intro i high
    let outAt := inputLayout (outputLane i high)
    let j : Fin 524288 := ⟨outAt,inputLayout_bound (outputLane i high)⟩
    let atCandidate := positionLayout (lane i high)
    let k : Fin 524288 := ⟨atCandidate,positionLayout_bound (lane i high)⟩
    rw [left21.values j,right20.values j,left20.values i high,right19.values i high,right18.values k]
    have evenData : bfRead s "input0" (inputLayout (lane i Bool.false)) =
        bfRead t "input0" (inputLayout (lane i Bool.false)) :=
      read_mapped (inputs _ (inputLayout_bound _))
    have oddData : bfRead s "input0" (inputLayout (lane i Bool.true)) =
        bfRead t "input0" (inputLayout (lane i Bool.true)) :=
      read_mapped (inputs _ (inputLayout_bound _))
    have cosWord : bfRead s "vto_copy_3" (oldPhaseAddr i.2.2.1 i.2.2.2 Bool.false) =
        bfRead t "candidate_vto_copy_2" (phaseIndex (lane i high)) := by
      rw [phase_of_lane]
      exact read_mapped (cos _ _ Bool.false high)
    have sinWord : bfRead s "vto_copy_4" (oldPhaseAddr i.2.2.1 i.2.2.2 Bool.false) =
        bfRead t "candidate_vto_copy_3" (phaseIndex (lane i high)) := by
      rw [phase_of_lane]
      exact read_mapped (sin _ _ Bool.false high)
    have firstProduct := bf_read _ _ _ _ (right13.values (lane i high))
    have negativeInput := bf_read _ _ _ _ (right14.values i)
    have secondProduct := bf_read _ _ _ _ (right16.values (lane i high))
    have negShared : bfRead b13 "input0" (inputLayout (lane i Bool.true)) =
        bfRead t "input0" (inputLayout (lane i Bool.true)) :=
      frame_bf (right13.frame "input0" _ (Or.inl (by decide)))
    cases high
    · simp only [Bool.false_eq_true,if_false]
      rw [ left19.frame "vsub" (inputHalf i) (Or.inl (by decide)),
        left18.frame "vsub" (inputHalf i) (Or.inl (by decide)),
        left17.frame "vsub" (inputHalf i) (Or.inl (by decide))]
      rw [left16.values i, right17.values (lane i Bool.false)]
      change bfCell (FP.sub .ieeeValue
        (bfRead a15 "vmul_5" (inputHalf i)) (bfRead a15 "vmul_6" (inputHalf i))) =
        bfCell (FP.add .ieeeValue
          (bfRead b16 "candidate_vmul_5" (positionLayout (lane i Bool.false)))
          (bfRead b16 "candidate_vmul_6" (positionLayout (lane i Bool.false))))
      rw [frame_bf (left15.frame "vmul_5" (inputHalf i) (Or.inl (by decide))),
        frame_bf (right16.frame "candidate_vmul_5" (positionLayout (lane i Bool.false)) (Or.inl (by decide))),
        frame_bf (right15.frame "candidate_vmul_5" (positionLayout (lane i Bool.false)) (Or.inl (by decide))),
        frame_bf (right14.frame "candidate_vmul_5" (positionLayout (lane i Bool.false)) (Or.inl (by decide)))]
      rw [bf_read _ _ _ _ (left14.values i), bf_read _ _ _ _ (left15.values i),
        firstProduct,secondProduct,right15.values i Bool.false]
      simp only [Bool.false_eq_true,if_false]
      rw [frame_bf (left14.frame "input0" (inputLayout (lane i Bool.true)) (Or.inl (by decide))),
        frame_bf (left14.frame "vto_copy_4" (oldPhaseAddr i.2.2.1 i.2.2.2 Bool.false) (Or.inl (by decide))),
        frame_bf (right15.frame "candidate_vto_copy_3" (phaseIndex (lane i Bool.false)) (Or.inl (by decide))),
        frame_bf (right14.frame "candidate_vto_copy_3" (phaseIndex (lane i Bool.false)) (Or.inl (by decide))),
        frame_bf (right13.frame "candidate_vto_copy_3" (phaseIndex (lane i Bool.false)) (Or.inl (by decide))),
        evenData,
        oddData,
        cosWord,
        sinWord,
        negativeInput,
        negShared]
      exact congrArg bfCell (subtract_product _ _ _).symm
    · simp only [Bool.true_eq,if_true]
      rw [left19.values i, right17.values (lane i Bool.true)]
      change bfCell (FP.add .ieeeValue
        (bfRead a18 "vmul_7" (inputHalf i)) (bfRead a18 "vmul_8" (inputHalf i))) =
        bfCell (FP.add .ieeeValue
          (bfRead b16 "candidate_vmul_5" (positionLayout (lane i Bool.true)))
          (bfRead b16 "candidate_vmul_6" (positionLayout (lane i Bool.true))))
      rw [frame_bf (left18.frame "vmul_7" (inputHalf i) (Or.inl (by decide))),
        frame_bf (right16.frame "candidate_vmul_5" (positionLayout (lane i Bool.true)) (Or.inl (by decide))),
        frame_bf (right15.frame "candidate_vmul_5" (positionLayout (lane i Bool.true)) (Or.inl (by decide))),
        frame_bf (right14.frame "candidate_vmul_5" (positionLayout (lane i Bool.true)) (Or.inl (by decide)))]
      rw [bf_read _ _ _ _ (left17.values i), bf_read _ _ _ _ (left18.values i),
        firstProduct,secondProduct,right15.values i Bool.true]
      simp only [Bool.true_eq,if_true]
      rw [frame_bf (left16.frame "input0" (inputLayout (lane i Bool.true)) (Or.inl (by decide))),
        frame_bf (left16.frame "vto_copy_3" (oldPhaseAddr i.2.2.1 i.2.2.2 Bool.false) (Or.inl (by decide))),
        frame_bf (left15.frame "input0" (inputLayout (lane i Bool.true)) (Or.inl (by decide))),
        frame_bf (left15.frame "vto_copy_3" (oldPhaseAddr i.2.2.1 i.2.2.2 Bool.false) (Or.inl (by decide))),
        frame_bf (left14.frame "input0" (inputLayout (lane i Bool.true)) (Or.inl (by decide))),
        frame_bf (left14.frame "vto_copy_3" (oldPhaseAddr i.2.2.1 i.2.2.2 Bool.false) (Or.inl (by decide))),
        frame_bf (left17.frame "input0" (inputLayout (lane i Bool.false)) (Or.inl (by decide))),
        frame_bf (left17.frame "vto_copy_4" (oldPhaseAddr i.2.2.1 i.2.2.2 Bool.false) (Or.inl (by decide))),
        frame_bf (left16.frame "input0" (inputLayout (lane i Bool.false)) (Or.inl (by decide))),
        frame_bf (left16.frame "vto_copy_4" (oldPhaseAddr i.2.2.1 i.2.2.2 Bool.false) (Or.inl (by decide))),
        frame_bf (left15.frame "input0" (inputLayout (lane i Bool.false)) (Or.inl (by decide))),
        frame_bf (left15.frame "vto_copy_4" (oldPhaseAddr i.2.2.1 i.2.2.2 Bool.false) (Or.inl (by decide))),
        frame_bf (left14.frame "input0" (inputLayout (lane i Bool.false)) (Or.inl (by decide))),
        frame_bf (left14.frame "vto_copy_4" (oldPhaseAddr i.2.2.1 i.2.2.2 Bool.false) (Or.inl (by decide))),
        frame_bf (right15.frame "candidate_vto_copy_3" (phaseIndex (lane i Bool.true)) (Or.inl (by decide))),
        frame_bf (right14.frame "candidate_vto_copy_3" (phaseIndex (lane i Bool.true)) (Or.inl (by decide))),
        frame_bf (right13.frame "candidate_vto_copy_3" (phaseIndex (lane i Bool.true)) (Or.inl (by decide))),
        evenData,
        oddData,
        cosWord,
        sinWord,
        frame_bf (right14.frame "input0" (inputLayout (lane i Bool.false)) (Or.inl (by decide))),
        frame_bf (right13.frame "input0" (inputLayout (lane i Bool.false)) (Or.inl (by decide)))]
      try rfl
  · intro r j outside
    rw [left21.frame r j (outside ("out",524288) (by simp [originalWrites])),
      left20.frame r j (outside ("vcat_2",524288) (by simp [originalWrites])),
      left19.frame r j (outside ("vadd",262144) (by simp [originalWrites])),
      left18.frame r j (outside ("vmul_8",262144) (by simp [originalWrites])),
      left17.frame r j (outside ("vmul_7",262144) (by simp [originalWrites])),
      left16.frame r j (outside ("vsub",262144) (by simp [originalWrites])),
      left15.frame r j (outside ("vmul_6",262144) (by simp [originalWrites])),
      left14.frame r j (outside ("vmul_5",262144) (by simp [originalWrites]))]
  · intro r j outside
    rw [right20.frame r j (outside ("out",524288) (by simp [candidateWrites])),
      right19.frame r j (outside ("candidate_vindex",524288) (by simp [candidateWrites])),
      right18.frame r j (outside ("candidate_vcat_1",524288) (by simp [candidateWrites])),
      right17.frame r j (outside ("candidate_vadd",524288) (by simp [candidateWrites])),
      right16.frame r j (outside ("candidate_vmul_6",524288) (by simp [candidateWrites])),
      right15.frame r j (outside ("candidate_vstack",524288) (by simp [candidateWrites])),
      right14.frame r j (outside ("candidate_vneg",262144) (by simp [candidateWrites])),
      right13.frame r j (outside ("candidate_vmul_5",524288) (by simp [candidateWrites]))]

#axiomsClean tail
end
end VeriTile.Triton.FP.RopeLayout.Interleave
