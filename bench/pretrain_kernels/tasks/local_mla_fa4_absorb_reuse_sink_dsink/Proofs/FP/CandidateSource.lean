import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

private abbrev forward := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Kernels.candidate.surfaceBody
private abbrev base := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev narrowingDonor := VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody
private abbrev direct := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.Kernels.candidate.surfaceBody
private abbrev target := Kernels.candidate.surfaceBody

private theorem append {names : Renaming} {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (second : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact second
  | cons head tail ih => exact .cons head ih

private theorem exponential (names : Renaming) {shape : TileShape}
    {a b : Op .real shape} (inside : OpCorrespondence names a b) :
    OpCorrespondence names (.exp a) (.exp b) := by
  constructor
  · intro α _ M p s
    simp only [evalOp, inside.evaluation]
  · intro α _ M p limits s
    simp only [Safety.safeOp, inside.safety]

private theorem logarithm (names : Renaming) {shape : TileShape}
    {a b : Op .real shape} (inside : OpCorrespondence names a b) :
    OpCorrespondence names (.log a) (.log b) := by
  constructor
  · intro α _ M p s
    simp only [evalOp, inside.evaluation]
  · intro α _ M p limits s
    simp only [Safety.safeOp, inside.safety]

private theorem floating_negation (names : Renaming) {shape : TileShape} (dtype : FloatDType)
    {a b : Op dtype.toTileDType shape} (inside : OpCorrespondence names a b) :
    OpCorrespondence names (.negFloat dtype a) (.negFloat dtype b) := by
  constructor
  · intro α _ M p s
    simp only [evalOp, inside.evaluation]
  · intro α _ M p limits s
    simp only [Safety.safeOp, inside.safety]

private theorem max_axis (names : Renaming) {shape : TileShape}
    (dimension : Fin shape.length) (keepDims : Bool)
    {a b : Op .real shape} (inside : OpCorrespondence names a b) :
    OpCorrespondence names (.reduceMax dimension keepDims a) (.reduceMax dimension keepDims b) := by
  constructor
  · intro α _ M p s
    simp only [evalOp, inside.evaluation]
  · intro α _ M p limits s
    simp only [Safety.safeOp, inside.safety]

local syntax "prove_candidate_source" : tactic
local macro_rules
  | `(tactic| prove_candidate_source) => `(tactic|
    first
    | prove_register_correspondence
    | (first
       | apply ProgramCorrespondence.cons
       | apply (compute_assignment _ .fp32)
       | apply assignment_between
       | apply addition
       | apply subtraction
       | apply multiplication
       | apply division
       | apply precision_scope
       | apply exponential
       | apply logarithm
       | apply (floating_negation _ .real)
       | apply max_axis)
      all_goals prove_candidate_source)

def forwardFirstNames : Renaming :=
  ⟨Equiv.refl _,
    (List.formPerm (["candidate_vto_copy_14", "candidate_vto_copy_18", "candidate_vto_copy_19", "candidate_vto_copy_20", "candidate_vto_copy_21", "candidate_vto_copy_22", "candidate_vto_copy_23", "candidate_vto_copy_24", "candidate_vto_copy_25", "candidate_vto_copy_26", "candidate_vto_copy_27", "candidate_vto_copy_28"] : List RegionName))⟩

theorem forwardFirstPart1 :
    ProgramCorrespondence forwardFirstNames ((forward.drop 0).take 40)
      ((target.drop 0).take 40) := by
  prove_register_correspondence

#axiomsClean forwardFirstPart1

theorem forwardFirstPart2 :
    ProgramCorrespondence forwardFirstNames ((forward.drop 40).take 35)
      ((target.drop 40).take 35) := by
  prove_register_correspondence

#axiomsClean forwardFirstPart2

theorem forwardFirstPart3 :
    ProgramCorrespondence forwardFirstNames ((forward.drop 75).take 39)
      ((target.drop 75).take 39) := by
  prove_register_correspondence

#axiomsClean forwardFirstPart3

theorem forwardFirstPart4 :
    ProgramCorrespondence forwardFirstNames ((forward.drop 114).take 41)
      ((target.drop 114).take 41) := by
  prove_register_correspondence

#axiomsClean forwardFirstPart4

theorem forwardFirstPart5 :
    ProgramCorrespondence forwardFirstNames ((forward.drop 155).take 36)
      ((target.drop 155).take 36) := by
  prove_register_correspondence

#axiomsClean forwardFirstPart5

theorem forwardFirstPart6 :
    ProgramCorrespondence forwardFirstNames ((forward.drop 191).take 35)
      ((target.drop 191).take 35) := by
  prove_register_correspondence

#axiomsClean forwardFirstPart6

theorem forwardFirstPart7 :
    ProgramCorrespondence forwardFirstNames ((forward.drop 226).take 35)
      ((target.drop 226).take 35) := by
  prove_register_correspondence

#axiomsClean forwardFirstPart7

theorem forwardFirstPart8 :
    ProgramCorrespondence forwardFirstNames ((forward.drop 261).take 33)
      ((target.drop 261).take 33) := by
  prove_register_correspondence

#axiomsClean forwardFirstPart8

theorem forwardFirstPart9 :
    ProgramCorrespondence forwardFirstNames ((forward.drop 294).take 35)
      ((target.drop 294).take 35) := by
  prove_register_correspondence

#axiomsClean forwardFirstPart9

theorem forwardFirstPart10 :
    ProgramCorrespondence forwardFirstNames ((forward.drop 329).take 34)
      ((target.drop 329).take 34) := by
  prove_candidate_source

#axiomsClean forwardFirstPart10

private def firstScoreProgram (body : List ComputeStmt) : List ComputeStmt :=
  (body.drop 0).take 40 ++ ((body.drop 40).take 35 ++ ((body.drop 75).take 39 ++
    ((body.drop 114).take 41 ++ ((body.drop 155).take 36 ++ ((body.drop 191).take 35 ++
    ((body.drop 226).take 35 ++ ((body.drop 261).take 33 ++ (body.drop 294).take 35)))))))

theorem firstScore :
    ProgramCorrespondence forwardFirstNames (forward.take 329) (target.take 329) := by
  have certificate : ProgramCorrespondence forwardFirstNames
      (firstScoreProgram forward) (firstScoreProgram target) :=
    append forwardFirstPart1 (append forwardFirstPart2 (append forwardFirstPart3
      (append forwardFirstPart4 (append forwardFirstPart5 (append forwardFirstPart6
      (append forwardFirstPart7 (append forwardFirstPart8 forwardFirstPart9)))))))
  have old : firstScoreProgram forward = forward.take 329 := rfl
  have new : firstScoreProgram target = target.take 329 := rfl
  exact old ▸ new ▸ certificate

#axiomsClean firstScore

def forwardSecondNames : Renaming :=
  ⟨(List.formPerm (["r69_value", "r70_value", "r71_value", "r72_value", "r73_value", "r74_value", "r75_value", "r76_value", "r77_value", "r78_value", "r79_value", "r80_value", "r81_value", "r82_value", "r83_value", "r84_value", "r85_value", "r86_value"] : List RegName))
      |>.trans (List.formPerm (["r69_z", "r70_z", "r71_z"] : List RegName))
      |>.trans (List.formPerm (["r71_col", "r72_col"] : List RegName))
      |>.trans (List.formPerm (["r71_group", "r72_group"] : List RegName))
      |>.trans (List.formPerm (["r71_lane", "r72_lane"] : List RegName))
      |>.trans (List.formPerm (["r71_left", "r72_left"] : List RegName))
      |>.trans (List.formPerm (["r71_right", "r72_right"] : List RegName))
      |>.trans (List.formPerm (["r71_row", "r72_row"] : List RegName))
      |>.trans (List.formPerm (["r72_z", "r73_z", "r74_z"] : List RegName))
      |>.trans (List.formPerm (["r74_col", "r75_col"] : List RegName))
      |>.trans (List.formPerm (["r74_lane", "r75_lane"] : List RegName))
      |>.trans (List.formPerm (["r74_left", "r75_left"] : List RegName))
      |>.trans (List.formPerm (["r74_right", "r75_right"] : List RegName))
      |>.trans (List.formPerm (["r74_row", "r75_row"] : List RegName))
      |>.trans (List.formPerm (["r75_z", "r76_z", "r77_z", "r78_z", "r79_z", "r80_z", "r81_z", "r82_z", "r83_z", "r84_z", "r85_z"] : List RegName))
      |>.trans (List.formPerm (["r83_lane", "r84_lane"] : List RegName))
      |>.trans (List.formPerm (["r83_maximum", "r84_maximum"] : List RegName))
      |>.trans (List.formPerm (["r83_row_values", "r84_row_values"] : List RegName))
      |>.trans (List.formPerm (["r83_total", "r84_total"] : List RegName))
      |>.trans (List.formPerm (["r83_weights", "r84_weights"] : List RegName))
      |>.trans (List.formPerm (["r85_col", "r86_col"] : List RegName))
      |>.trans (List.formPerm (["r85_lane", "r86_lane"] : List RegName))
      |>.trans (List.formPerm (["r85_left", "r86_left"] : List RegName))
      |>.trans (List.formPerm (["r85_right", "r86_right"] : List RegName))
      |>.trans (List.formPerm (["r85_row", "r86_row"] : List RegName)),
    (List.formPerm (["candidate_vto_copy_14", "candidate_vto_copy_18"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_21", "candidate_vto_copy_22"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_28", "candidate_vto_copy_29", "candidate_vto_copy_30", "candidate_vto_copy_31", "candidate_vto_copy_32", "candidate_vto_copy_33", "candidate_vto_copy_34"] : List RegionName))⟩

theorem forwardSecondPart1 :
    ProgramCorrespondence forwardSecondNames ((forward.drop 363).take 32)
      ((target.drop 374).take 32) := by
  prove_register_correspondence

#axiomsClean forwardSecondPart1

theorem forwardSecondPart2 :
    ProgramCorrespondence forwardSecondNames ((forward.drop 395).take 27)
      ((target.drop 406).take 27) := by
  prove_register_correspondence

#axiomsClean forwardSecondPart2

theorem forwardSecondPart3 :
    ProgramCorrespondence forwardSecondNames ((forward.drop 422).take 34)
      ((target.drop 433).take 34) := by
  prove_candidate_source

#axiomsClean forwardSecondPart3

theorem secondScore :
    ProgramCorrespondence forwardSecondNames ((forward.drop 363).take 59)
      ((target.drop 374).take 59) := by
  have old : (forward.drop 363).take 32 ++ (forward.drop 395).take 27 =
      (forward.drop 363).take 59 := rfl
  have new : (target.drop 374).take 32 ++ (target.drop 406).take 27 =
      (target.drop 374).take 59 := rfl
  exact old ▸ new ▸ append forwardSecondPart1 forwardSecondPart2

#axiomsClean secondScore

def firstLogSumExpNames : Renaming :=
  ⟨Equiv.refl _,
    (List.formPerm (["candidate_vcat_7", "candidate_vcat_2"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vlogsumexp_2", "candidate_vlogsumexp"] : List RegionName))⟩

theorem firstLogSumExp :
    ProgramCorrespondence firstLogSumExpNames ((direct.drop 358).take 11)
      ((target.drop 363).take 11) := by
  prove_candidate_source

#axiomsClean firstLogSumExp

def secondLogSumExpNames : Renaming :=
  ⟨(List.formPerm (["r83_lane", "r87_lane"] : List RegName))
      |>.trans (List.formPerm (["r83_maximum", "r87_maximum"] : List RegName))
      |>.trans (List.formPerm (["r83_row_values", "r87_row_values"] : List RegName))
      |>.trans (List.formPerm (["r83_total", "r87_total"] : List RegName))
      |>.trans (List.formPerm (["r83_value", "r87_value"] : List RegName))
      |>.trans (List.formPerm (["r83_weights", "r87_weights"] : List RegName))
      |>.trans (List.formPerm (["r83_z", "r87_z"] : List RegName)),
    (List.formPerm (["candidate_vcat_8", "candidate_vcat_3"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vlogsumexp_3", "candidate_vlogsumexp_1"] : List RegionName))⟩

theorem secondLogSumExp :
    ProgramCorrespondence secondLogSumExpNames ((direct.drop 435).take 11)
      ((target.drop 467).take 11) := by
  prove_candidate_source

#axiomsClean secondLogSumExp

def firstGradientLoadNames : Renaming :=
  ⟨(List.formPerm (["r86_value", "r92_value"] : List RegName))
      |>.trans (List.formPerm (["r86_z", "r92_z"] : List RegName)),
    (List.formPerm (["candidate_vto_copy_46", "candidate_vto_copy_38"] : List RegionName))⟩

theorem firstGradientLoad :
    ProgramCorrespondence firstGradientLoadNames ((direct.drop 456).take 5)
      ((target.drop 500).take 5) := by
  prove_register_correspondence

#axiomsClean firstGradientLoad

def firstGradientTailNames : Renaming :=
  ⟨(List.formPerm (["r88_value", "r94_value", "r100_value"] : List RegName))
      |>.trans (List.formPerm (["r88_z", "r94_z", "r100_z"] : List RegName))
      |>.trans (List.formPerm (["r89_lane", "r95_lane"] : List RegName))
      |>.trans (List.formPerm (["r89_value", "r95_value", "r101_value"] : List RegName))
      |>.trans (List.formPerm (["r89_z", "r95_z", "r101_z"] : List RegName))
      |>.trans (List.formPerm (["r90_value", "r96_value", "r102_value"] : List RegName))
      |>.trans (List.formPerm (["r90_z", "r96_z", "r102_z"] : List RegName))
      |>.trans (List.formPerm (["r91_value", "r97_value"] : List RegName))
      |>.trans (List.formPerm (["r91_z", "r97_z"] : List RegName))
      |>.trans (List.formPerm (["r92_value", "r98_value"] : List RegName))
      |>.trans (List.formPerm (["r92_z", "r98_z"] : List RegName))
      |>.trans (List.formPerm (["r93_value", "r99_value"] : List RegName))
      |>.trans (List.formPerm (["r93_z", "r99_z"] : List RegName))
      |>.trans (List.formPerm (["r94_lane", "r100_lane"] : List RegName)),
    (List.formPerm (["candidate_vcat_10", "candidate_vcat_5"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vmul_25", "candidate_vmul_23"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vmul_29", "candidate_vmul_27"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vsub_9", "candidate_vsub_7"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_46", "candidate_vto_copy_38"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_51", "candidate_vto_copy_43"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_55", "candidate_vto_copy_47", "candidate_vto_copy_39"] : List RegionName))⟩

theorem firstGradientTailPart1 :
    ProgramCorrespondence firstGradientTailNames ((direct.drop 466).take 26)
      ((target.drop 510).take 26) := by
  prove_candidate_source

#axiomsClean firstGradientTailPart1

theorem firstGradientTailPart2 :
    ProgramCorrespondence firstGradientTailNames ((direct.drop 492).take 21)
      ((target.drop 536).take 21) := by
  prove_candidate_source

#axiomsClean firstGradientTailPart2

def secondGradientTailNames : Renaming :=
  ⟨(List.formPerm (["r100_value", "r106_value", "r112_value"] : List RegName))
      |>.trans (List.formPerm (["r100_z", "r106_z", "r112_z"] : List RegName))
      |>.trans (List.formPerm (["r101_value", "r107_value", "r113_value"] : List RegName))
      |>.trans (List.formPerm (["r101_z", "r107_z", "r113_z"] : List RegName))
      |>.trans (List.formPerm (["r102_value", "r108_value", "r114_value"] : List RegName))
      |>.trans (List.formPerm (["r102_z", "r108_z", "r114_z"] : List RegName))
      |>.trans (List.formPerm (["r103_value", "r109_value"] : List RegName))
      |>.trans (List.formPerm (["r103_z", "r109_z"] : List RegName))
      |>.trans (List.formPerm (["r104_lane", "r110_lane"] : List RegName))
      |>.trans (List.formPerm (["r98_value", "r104_value", "r110_value"] : List RegName))
      |>.trans (List.formPerm (["r98_z", "r104_z", "r110_z"] : List RegName))
      |>.trans (List.formPerm (["r99_lane", "r105_lane"] : List RegName))
      |>.trans (List.formPerm (["r99_value", "r105_value", "r111_value"] : List RegName))
      |>.trans (List.formPerm (["r99_z", "r105_z", "r111_z"] : List RegName)),
    (List.formPerm (["candidate_vadd_14", "candidate_vadd_12"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vadd_15", "candidate_vadd_13"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vcat_10", "candidate_vcat_5"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vmul_31", "candidate_vmul_29"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vmul_35", "candidate_vmul_33"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vsub_13", "candidate_vsub_11"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_55", "candidate_vto_copy_47"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_56", "candidate_vto_copy_48"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_60", "candidate_vto_copy_52"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_61", "candidate_vto_copy_53"] : List RegionName))⟩

theorem secondGradientTailPart1 :
    ProgramCorrespondence secondGradientTailNames ((direct.drop 518).take 26)
      ((target.drop 562).take 26) := by
  prove_candidate_source

#axiomsClean secondGradientTailPart1

theorem secondGradientTailPart2 :
    ProgramCorrespondence secondGradientTailNames ((direct.drop 544).take 26)
      ((target.drop 588).take 26) := by
  prove_candidate_source

#axiomsClean secondGradientTailPart2

theorem secondGradientTailPart3 :
    ProgramCorrespondence secondGradientTailNames ((direct.drop 570).take 9)
      ((target.drop 614).take 9) := by
  prove_register_correspondence

#axiomsClean secondGradientTailPart3

def firstNormalizeNames : Renaming :=
  ⟨Equiv.refl _,
    (List.formPerm (["candidate_vcat_7", "candidate_vcat_2"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vmasked_fill_4", "candidate_vmasked_fill_2"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vsoftmax_2", "candidate_vsoftmax"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_37", "candidate_vto_copy_27"] : List RegionName))⟩

theorem firstNormalization :
    ProgramCorrespondence firstNormalizeNames ((direct.drop 328).take 21) ((target.drop 329).take 21) := by
  prove_candidate_source

#axiomsClean firstNormalization

def secondNormalizeNames : Renaming :=
  ⟨(List.formPerm (["r78_value", "r82_value"] : List RegName))
      |>.trans (List.formPerm (["r78_z", "r82_z"] : List RegName))
      |>.trans (List.formPerm (["r79_value", "r83_value"] : List RegName))
      |>.trans (List.formPerm (["r79_z", "r83_z"] : List RegName))
      |>.trans (List.formPerm (["r80_lane", "r84_lane"] : List RegName))
      |>.trans (List.formPerm (["r80_maximum", "r84_maximum"] : List RegName))
      |>.trans (List.formPerm (["r80_row_values", "r84_row_values"] : List RegName))
      |>.trans (List.formPerm (["r80_total", "r84_total"] : List RegName))
      |>.trans (List.formPerm (["r80_value", "r84_value"] : List RegName))
      |>.trans (List.formPerm (["r80_weights", "r84_weights"] : List RegName))
      |>.trans (List.formPerm (["r80_z", "r84_z"] : List RegName)),
    (List.formPerm (["candidate_vcat_8", "candidate_vcat_3"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vmasked_fill_5", "candidate_vmasked_fill_3"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vsoftmax_3", "candidate_vsoftmax_1"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_41", "candidate_vto_copy_33"] : List RegionName))⟩

theorem secondNormalization :
    ProgramCorrespondence secondNormalizeNames ((direct.drop 405).take 21) ((target.drop 433).take 21) := by
  prove_candidate_source

#axiomsClean secondNormalization

def joinNormalizersNames : Renaming :=
  ⟨(List.formPerm (["r85_value", "r89_value"] : List RegName))
      |>.trans (List.formPerm (["r85_z", "r89_z"] : List RegName)),
    (List.formPerm (["candidate_vcat_10", "candidate_vcat_5"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vlogsumexp_2", "candidate_vlogsumexp"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vlogsumexp_3", "candidate_vlogsumexp_1"] : List RegionName))⟩

theorem joinNormalizers :
    ProgramCorrespondence joinNormalizersNames ((direct.drop 451).take 5)
      ((target.drop 483).take 5) := by
  prove_register_correspondence

#axiomsClean joinNormalizers

def gradientProjectionNames : Renaming :=
  ⟨(List.formPerm (["r51_col", "r91_col"] : List RegName))
      |>.trans (List.formPerm (["r51_lane", "r91_lane"] : List RegName))
      |>.trans (List.formPerm (["r51_left", "r91_left"] : List RegName))
      |>.trans (List.formPerm (["r51_right", "r91_right"] : List RegName))
      |>.trans (List.formPerm (["r51_row", "r91_row"] : List RegName))
      |>.trans (List.formPerm (["r51_value", "r91_value"] : List RegName)),
    Equiv.refl _⟩

theorem gradientProjection :
    ProgramCorrespondence gradientProjectionNames ((direct.drop 266).take 8)
      ((target.drop 492).take 8) := by
  prove_register_correspondence

#axiomsClean gradientProjection

def valueJoinNames : Renaming :=
  ⟨(List.formPerm (["r80_value", "r88_value"] : List RegName))
      |>.trans (List.formPerm (["r80_z", "r88_z"] : List RegName)),
    (List.formPerm (["candidate_vcat_2", "candidate_vcat_4"] : List RegionName))⟩

theorem valueJoin :
    ProgramCorrespondence valueJoinNames ((base.drop 426).take 5)
      ((target.drop 478).take 5) := by
  prove_register_correspondence

#axiomsClean valueJoin

def valueAdjointNames : Renaming :=
  ⟨(List.formPerm (["r81_col", "r90_col"] : List RegName))
      |>.trans (List.formPerm (["r81_group", "r90_group"] : List RegName))
      |>.trans (List.formPerm (["r81_lane", "r90_lane"] : List RegName))
      |>.trans (List.formPerm (["r81_left", "r90_left"] : List RegName))
      |>.trans (List.formPerm (["r81_right", "r90_right"] : List RegName))
      |>.trans (List.formPerm (["r81_row", "r90_row"] : List RegName))
      |>.trans (List.formPerm (["r81_value", "r90_value"] : List RegName)),
    (List.formPerm (["candidate_vcat_2", "candidate_vcat_4"] : List RegionName))⟩

theorem valueAdjoint :
    ProgramCorrespondence valueAdjointNames ((base.drop 431).take 4)
      ((target.drop 488).take 4) := by
  prove_register_correspondence

#axiomsClean valueAdjoint

def firstValueDotNames : Renaming :=
  ⟨(List.formPerm (["r64_col", "r68_col"] : List RegName))
      |>.trans (List.formPerm (["r64_lane", "r68_lane"] : List RegName))
      |>.trans (List.formPerm (["r64_left", "r68_left"] : List RegName))
      |>.trans (List.formPerm (["r64_right", "r68_right"] : List RegName))
      |>.trans (List.formPerm (["r64_row", "r68_row"] : List RegName))
      |>.trans (List.formPerm (["r64_value", "r68_value"] : List RegName)),
    (List.formPerm (["candidate_vto_copy_19", "candidate_vto_copy_22"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_24", "candidate_vto_copy_28"] : List RegionName))⟩

theorem firstValueDot :
    ProgramCorrespondence firstValueDotNames ((base.drop 335).take 8)
      ((target.drop 355).take 8) := by
  prove_register_correspondence

#axiomsClean firstValueDot

def secondValueDotNames : Renaming :=
  ⟨(List.formPerm (["r79_col", "r86_col"] : List RegName))
      |>.trans (List.formPerm (["r79_lane", "r86_lane"] : List RegName))
      |>.trans (List.formPerm (["r79_left", "r86_left"] : List RegName))
      |>.trans (List.formPerm (["r79_right", "r86_right"] : List RegName))
      |>.trans (List.formPerm (["r79_row", "r86_row"] : List RegName))
      |>.trans (List.formPerm (["r79_value", "r86_value"] : List RegName)),
    (List.formPerm (["candidate_vto_copy_19", "candidate_vto_copy_22"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_29", "candidate_vto_copy_34"] : List RegionName))⟩

theorem secondValueDot :
    ProgramCorrespondence secondValueDotNames ((base.drop 418).take 8)
      ((target.drop 459).take 8) := by
  prove_register_correspondence

#axiomsClean secondValueDot

def firstNarrowNames : Renaming :=
  ⟨(List.formPerm (["r66_value", "r67_value"] : List RegName))
      |>.trans (List.formPerm (["r66_z", "r67_z"] : List RegName)),
    (List.formPerm (["candidate_vto_copy_25", "candidate_vto_copy_28"] : List RegionName))⟩

theorem firstNarrow :
    ProgramCorrespondence firstNarrowNames ((narrowingDonor.drop 341).take 5)
      ((target.drop 350).take 5) := by
  prove_register_correspondence

#axiomsClean firstNarrow

def secondNarrowNames : Renaming :=
  ⟨(List.formPerm (["r79_value", "r85_value"] : List RegName))
      |>.trans (List.formPerm (["r79_z", "r85_z"] : List RegName)),
    (List.formPerm (["candidate_vto_copy_29", "candidate_vto_copy_34"] : List RegionName))⟩

theorem secondNarrow :
    ProgramCorrespondence secondNarrowNames ((narrowingDonor.drop 407).take 5)
      ((target.drop 454).take 5) := by
  prove_register_correspondence

#axiomsClean secondNarrow

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateSource
