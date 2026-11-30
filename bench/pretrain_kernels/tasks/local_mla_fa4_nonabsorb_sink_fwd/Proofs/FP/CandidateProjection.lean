import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate63OutputStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate74OutputStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate75OutputCopy
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate76OutputStep

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.CandidateProjection
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.Structural.RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore (candidate63 candidate74 candidate75 candidate76)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7000000
set_option pp.maxSteps 250

private def names : Renaming :=
  ⟨((Equiv.swap "r76_row" "r82_row").trans (Equiv.swap "r76_col" "r82_col")).trans
    (((Equiv.swap "r76_lane" "r82_lane").trans (Equiv.swap "r76_left" "r82_left")).trans
    ((Equiv.swap "r76_right" "r82_right").trans (Equiv.swap "r76_value" "r82_value"))),
    Equiv.swap ("candidate_vcat_4" : RegionName) "candidate_vcat_6"⟩

theorem corresponding_projection :
    ProgramCorrespondence names candidate76.surfaceBody
      ((Kernels.candidate.surfaceBody.drop 421).take 8) := by
  prove_register_correspondence


private def names67 : Renaming :=
  ⟨(Equiv.swap "r63_row" "r67_row").trans ((Equiv.swap "r63_col" "r67_col").trans ((Equiv.swap "r63_lane" "r67_lane").trans ((Equiv.swap "r63_group" "r67_group").trans ((Equiv.swap "r63_left" "r67_left").trans ((Equiv.swap "r63_right" "r67_right").trans ((Equiv.swap "r63_value" "r67_value"))))))),
    Equiv.swap ("candidate_vto_copy_22" : RegionName) "candidate_vto_copy_25"⟩

theorem corresponding_stage67 :
    ProgramCorrespondence names67 candidate63.surfaceBody
     ((Kernels.candidate.surfaceBody.drop 346).take 4) := by
  prove_register_correspondence

#axiomsClean corresponding_stage67

private def names80 : Renaming :=
  ⟨(Equiv.swap "r74_row" "r80_row").trans ((Equiv.swap "r74_col" "r80_col").trans ((Equiv.swap "r74_lane" "r80_lane").trans ((Equiv.swap "r74_group" "r80_group").trans ((Equiv.swap "r74_left" "r80_left").trans ((Equiv.swap "r74_right" "r80_right").trans ((Equiv.swap "r74_value" "r80_value"))))))),
    Equiv.swap ("candidate_vto_copy_25" : RegionName) "candidate_vto_copy_29"⟩

theorem corresponding_stage80 :
    ProgramCorrespondence names80 candidate74.surfaceBody
     ((Kernels.candidate.surfaceBody.drop 412).take 4) := by
  prove_register_correspondence

#axiomsClean corresponding_stage80

private def names81 : Renaming :=
  ⟨(Equiv.swap "r75_z" "r81_z").trans ((Equiv.swap "r75_value" "r81_value")),
    Equiv.swap ("candidate_vcat_4" : RegionName) "candidate_vcat_6"⟩

theorem corresponding_stage81 :
    ProgramCorrespondence names81 candidate75.surfaceBody
     ((Kernels.candidate.surfaceBody.drop 416).take 5) := by
  prove_register_correspondence

#axiomsClean corresponding_stage81

#axiomsClean corresponding_projection

open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs FirstHeadRows bf weight16 model runOutputCandidate63 runOutputCandidate74
    widthCandidate75 widthCandidate75_exact runCandidate75 safeCandidate75 stageWordsCandidate75 frameCandidate75
    runOutputCandidate76At widthCandidate76_exact)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

private theorem preserve_memory (map : Renaming) (s t : State Word) (written r : RegionName)
    (size off : Nat) (outside : r ≠ map.regions written)
    (preserved : ∀ q i, q ≠ written ∨ size ≤ i → t.mem q i = (relabel map.symm s).mem q i) :
    (relabel map t).mem r off = s.mem r off := by
  have away : map.regions.symm r ≠ written := by
    intro equal
    exact outside ((map.regions.apply_symm_apply r).symm.trans (congrArg map.regions equal))
  calc
    (relabel map t).mem r off = (relabel map (relabel map.symm s)).mem r off :=
      preserved (map.regions.symm r) off (Or.inl away)
    _ = s.mem r off := by rw [relabel_inverse]

theorem execute_first_value (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (weights : FirstHeadRows s "candidate_vto_copy_25" 8 (fun j => bf (weight16 j)))
    (values : MemoryAs s "candidate_vbmm_1" 262144 (fun _ => bf plus16))
    (readWeights : 131072 ≤ limits "candidate_vto_copy_25")
    (readValues : 262144 ≤ limits "candidate_vbmm_1") (write : 131072 ≤ limits "candidate_vbmm_3") :
    ∃ t, Trace (model rest) limits ((Kernels.candidate.surfaceBody.drop 346).take 4) s t ∧
      FirstHeadRows t "candidate_vbmm_3" 8 (fun _ => bf plus16) ∧
      ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_3" → t.mem r i = s.mem r i := by
  let seed := relabel names67.symm s
  obtain ⟨u, ran, frame, word⟩ := runOutputCandidate63 rest (sourceBounds names67 limits)
    seed weights values readWeights readValues write
  have observed := corresponding_stage67.transfer (model rest) limits s u ran.ran ran.safe
  refine ⟨relabel names67 u, ⟨observed.1, observed.2⟩, word, ?_⟩
  intro r i outside
  exact preserve_memory names67 s u "candidate_vbmm_3" r 131072 i outside frame

theorem execute_second_value (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (weights : FirstHeadRows s "candidate_vto_copy_29" 8 (fun j => bf (weight16 j)))
    (values : MemoryAs s "candidate_vbmm_1" 262144 (fun _ => bf plus16))
    (readWeights : 131072 ≤ limits "candidate_vto_copy_29")
    (readValues : 262144 ≤ limits "candidate_vbmm_1") (write : 131072 ≤ limits "candidate_vbmm_5") :
    ∃ t, Trace (model rest) limits ((Kernels.candidate.surfaceBody.drop 412).take 4) s t ∧
      FirstHeadRows t "candidate_vbmm_5" 8 (fun _ => bf plus16) ∧
      ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_5" → t.mem r i = s.mem r i := by
  let seed := relabel names80.symm s
  obtain ⟨u, ran, frame, word⟩ := runOutputCandidate74 rest (sourceBounds names80 limits)
    seed weights values readWeights readValues write
  have observed := corresponding_stage80.transfer (model rest) limits s u ran.ran ran.safe
  refine ⟨relabel names80 u, ⟨observed.1, observed.2⟩, word, ?_⟩
  intro r i outside
  exact preserve_memory names80 s u "candidate_vbmm_5" r 131072 i outside frame

attribute [local irreducible] runCandidate75 in
private theorem concatenate_at (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (rows : Nat) (fit : rows ≤ 262144) (complete : 1024 ≤ rows)
    (word : FirstHeadRows s "candidate_vbmm_3" 8 (fun _ => bf plus16))
    (readFirst : 131072 ≤ limits "candidate_vbmm_3")
    (readSecond : 131072 ≤ limits "candidate_vbmm_5")
    (write : rows ≤ limits "candidate_vcat_4") :
    ∃ t, Trace (model rest) limits (widthCandidate75 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vcat_4" 1024 (fun _ => bf plus16) ∧
      ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vcat_4" ∨ rows ≤ i → t.mem r i = s.mem r i := by
  let next := runCandidate75 rest rows s
  exact ⟨next.val, ⟨next.property, safeCandidate75 rest rows s limits readFirst readSecond fit write⟩,
    stageWordsCandidate75 rest rows s complete word,
    frameCandidate75 rest rows s⟩

theorem execute_concat (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (word : FirstHeadRows s "candidate_vbmm_3" 8 (fun _ => bf plus16))
    (readFirst : 131072 ≤ limits "candidate_vbmm_3")
    (readSecond : 131072 ≤ limits "candidate_vbmm_5")
    (write : 262144 ≤ limits "candidate_vcat_6") :
    ∃ t, Trace (model rest) limits ((Kernels.candidate.surfaceBody.drop 416).take 5) s t ∧
      MemoryAs t "candidate_vcat_6" 1024 (fun _ => bf plus16) ∧
      ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vcat_6" → t.mem r i = s.mem r i := by
  let seed := relabel names81.symm s
  obtain ⟨u, ran, values, frame⟩ := concatenate_at rest (sourceBounds names81 limits) seed
    262144 (Nat.le_refl _) (by decide) word readFirst readSecond write
  have source := widthCandidate75_exact
  have r : run (model rest) candidate75.surfaceBody seed = some u := by
    simpa only [source] using ran.ran
  have checked : Safety.traceSafeList (model rest) (sourceBounds names81 limits) candidate75.surfaceBody seed := by
    simpa only [source] using ran.safe
  have actual := corresponding_stage81.transfer (model rest) limits s u r checked
  refine ⟨relabel names81 u, ⟨actual.1, actual.2⟩, values, ?_⟩
  intro r i outside
  exact preserve_memory names81 s u "candidate_vcat_4" r 262144 i outside frame

theorem execute_projection (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (left : MemoryAs s "candidate_vcat_6" 1024 (fun _ => bf plus16))
    (right : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16))
    (readLeft : 262144 ≤ limits "candidate_vcat_6")
    (readRight : 524288 ≤ limits "candidate_vto_copy_6")
    (write : 131072 ≤ limits "candidate_vmm_3") :
    ∃ t, Trace (model rest) limits ((Kernels.candidate.surfaceBody.drop 421).take 8) s t ∧
      t.mem "candidate_vmm_3" 0 = bf plus16 := by
  let seed := relabel names.symm s
  obtain ⟨u, ran, _, value⟩ := runOutputCandidate76At rest (sourceBounds names limits) 131072
    seed left right readLeft readRight write rfl
  have source := widthCandidate76_exact
  have r : run (model rest) candidate76.surfaceBody seed = some u := by
    simpa only [source] using ran.ran
  have checked : Safety.traceSafeList (model rest) (sourceBounds names limits) candidate76.surfaceBody seed := by
    simpa only [source] using ran.safe
  have actual := corresponding_projection.transfer (model rest) limits s u r checked
  exact ⟨relabel names u, ⟨actual.1, actual.2⟩, value⟩

#axiomsClean execute_first_value
#axiomsClean execute_second_value
#axiomsClean execute_concat
#axiomsClean execute_projection

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.CandidateProjection
