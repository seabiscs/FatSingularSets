module

import Lean

/-!
Run from the built Lake project root with `lake env lean --run scripts/CheckProofAxioms.lean`.
The audit loads the private environment and checks the transitive axiom footprint
of every declaration contributed by this project and its vendored DeGiorgi
modules, including private and compiler-generated declarations.
-/

open Lean

private def proofRoots : Array (Name × Name) := #[
  (`FatSingularSets.IsLocalMinimizer.smooth_regularSet, `FatSingularSets.RegularSmoothness),
  (`FatSingularSets.IsLocalMinimizer.contDiffOn_regularSet, `FatSingularSets.RegularSmoothness),
  (`FatSingularSets.interior_schauder, `FatSingularSets.RegularSmoothness),
  (`FatSingularSets.IsLocalMinimizer.mem_regularSet_planar, `FatSingularSets.PlanarRegularity),
  (`FatSingularSets.IsLocalMinimizer.exists_planar_higher_gradient, `FatSingularSets.PlanarRegularity),
  (`FatSingularSets.exists_uniform_singularSet_dimension_gap, `FatSingularSets.PartialRegularity),
  (`FatSingularSets.IsLocalMinimizer.dimH_singularSet_lt, `FatSingularSets.PartialRegularity),
  (`FatSingularSets.exists_uniform_localHasW1pGradient, `FatSingularSets.LocalHigherDifferentiability),
  (`FatSingularSets.exists_fat_singular_minimizer, `FatSingularSets.Frozen.Theorem11),
  (`FatSingularSets.exists_fat_singular_minimizer_with_sharpness, `FatSingularSets.JointSharpness),
  (`FatSingularSets.singular_set_dimension_supremum, `FatSingularSets.Frozen.Corollary12),
  (`FatSingularSets.sobolev_threshold_two_iff, `FatSingularSets.SharpnessRemarks),
  (`FatSingularSets.tendsto_blowup_exponent_zero, `FatSingularSets.SharpnessRemarks),
  (`FatSingularSets.sharp_exponent_of_cantor_cylinder_ae_power, `FatSingularSets.WeakPowerNecessity),
  (`FatSingularSets.cantor_power_necessity_ae, `FatSingularSets.WeakPowerNecessity),
  (`FatSingularSets.tendsto_average_norm_sub_weakGradient_cantorCylinder, `FatSingularSets.NoLebesguePoints),
  (`FatSingularSets.exists_fat_singular_minimizer_memW2q, `FatSingularSets.SharpnessRemarks),
  (`FatSingularSets.lt_codimension_of_lt_sobolev_threshold, `FatSingularSets.SharpnessRemarks),
  (`FatSingularSets.exists_quantitative_fat_singular_minimizer, `FatSingularSets.AllDimensionsConstruction),
  (`FatSingularSets.tendsto_target_and_ellipticity_ratio_atTop, `FatSingularSets.SharpnessRemarks),
  (`FatSingularSets.exists_uniform_singularSet_dimension_gap_of_ratio, `FatSingularSets.UniformRatio),
  (`FatSingularSets.eventually_dim_or_ratio_gt_of_tendsto_dimH_singularSet, `FatSingularSets.UniformRatio),
  (`FatSingularSets.IsLocalMinimizer.singularSet_eq_all_radii, `FatSingularSets.PlanarRegularity),
  (`FatSingularSets.quadratic_add_perturbation, `FatSingularSets.QuadraticPerturbation),
  (`FatSingularSets.quadratic_sub_perturbation, `FatSingularSets.QuadraticPerturbation),
  (`FatSingularSets.hasSkewColumnRepresentation_iff, `FatSingularSets.FullNullLagrangian),
  (`FatSingularSets.hasSkewColumnMatrixRepresentation_iff, `FatSingularSets.FullNullLagrangian),
  (`FatSingularSets.IsQuadraticNullLagrangian.directSum, `FatSingularSets.NullDirectSum),
  (`FatSingularSets.integral_fderiv_quadraticNullLagrangian_eq_zero, `FatSingularSets.FullNullLagrangian),
  (`FatSingularSets.hausdorff_measure_lower_bound, `FatSingularSets.HausdorffMeasure),
  (`FatSingularSets.ConeComparison.modelOrder_minimal, `FatSingularSets.ConeComparison),
  (`FatSingularSets.ConeComparison.modelOrder_spec, `FatSingularSets.ConeComparison),
  (`FatSingularSets.ConeComparison.tendsto_modelOrder_atTop, `FatSingularSets.ModelOrderLimit),
  (`FatSingularSets.ModelMap.iteratedFDeriv_g_smul, `FatSingularSets.ModelHomogeneity),
  (`FatSingularSets.ModelMap.model_derivative_power_bounds, `FatSingularSets.ModelSobolevBounds),
  (`FatSingularSets.ModelMap.gradient_eq_H_gauge, `FatSingularSets.ModelMap),
  (`FatSingularSets.ModelMap.norm_H, `FatSingularSets.ModelMap),
  (`FatSingularSets.ModelMap.H_lipschitz_and_derivative_bound, `FatSingularSets.ModelMap),
  (`FatSingularSets.ConeIdentity.associated_Q_gradient_eq_kappa, `FatSingularSets.ConeIdentity),
  (`FatSingularSets.ConeIdentity.pairing_gradient_eq_kappa_of_two_le, `FatSingularSets.PositiveEvenOrder),
  (`FatSingularSets.ConeComparison.modelOrder_cone_and_gradient_bounds, `FatSingularSets.ConeComparison),
  (`FatSingularSets.PrescribedRadius.cone_estimates, `FatSingularSets.PrescribedRadius),
  (`FatSingularSets.ConeKernel.kappa_deriv_one_neg, `FatSingularSets.ConeObstruction),
  (`FatSingularSets.ConeComparison.exists_unit_negative_cone_secant, `FatSingularSets.ConeObstruction),
  (`FatSingularSets.ConeComparison.eventually_not_cone_bound_of_fixed_order, `FatSingularSets.ConeObstruction),
  (`FatSingularSets.ModelMap.model_memW22_iff, `FatSingularSets.ModelSobolev),
  (`FatSingularSets.ModelMap.model_locally_memW22_iff, `FatSingularSets.ModelSobolev),
  (`FatSingularSets.ConeKernel.kappa_deriv_one_neg_of_two_le, `FatSingularSets.PositiveEvenOrder),
  (`FatSingularSets.ConeComparison.exists_unit_negative_cone_secant_of_two_le, `FatSingularSets.PositiveEvenOrder),
  (`FatSingularSets.ConeComparison.eventually_not_cone_bound_of_fixed_order_of_two_le, `FatSingularSets.PositiveEvenOrder),
  (`FatSingularSets.CellCutoff.clocks_bounds, `FatSingularSets.CellCutoff),
  (`FatSingularSets.PrescribedRadius.deriv_le_cutoffSlope, `FatSingularSets.PrescribedRadius),
  (`FatSingularSets.PrescribedRadius.offset_lipschitz, `FatSingularSets.PrescribedRadius),
  (`FatSingularSets.PrescribedRadius.norm_phi_sub_id_bound, `FatSingularSets.PrescribedRadius),
  (`FatSingularSets.PrescribedRadius.norm_second_phi_bound, `FatSingularSets.PrescribedRadius),
  (`FatSingularSets.PrescribedRadius.phi_inverse, `FatSingularSets.PrescribedRadius),
  (`FatSingularSets.PrescribedRadius.phi_injective, `FatSingularSets.PrescribedRadius),
  (`FatSingularSets.PrescribedRadius.norm_columns_phi_sub_id, `FatSingularSets.WarpBounds),
  (`FatSingularSets.PrescribedRadius.phi_derivative_estimates, `FatSingularSets.WarpBounds),
  (`FatSingularSets.CellMap.exists_puncturedGauge_inverse, `FatSingularSets.GaugeDiffeomorphism),
  (`FatSingularSets.CellMap.component_derivative_formula, `FatSingularSets.GaugeDiffeomorphism),
  (`FatSingularSets.CellMap.gauge_level_formulas, `FatSingularSets.GaugeDiffeomorphism),
  (`FatSingularSets.CellMap.gauge_half_level_separation, `FatSingularSets.GaugeDiffeomorphism),
  (`FatSingularSets.PrescribedRadius.puncturedGauge_inverse, `FatSingularSets.PrescribedRadius),
  (`FatSingularSets.PrescribedRadius.component_derivative_formula, `FatSingularSets.PrescribedRadius),
  (`FatSingularSets.PrescribedRadius.gauge_level_formulas, `FatSingularSets.PrescribedRadius),
  (`FatSingularSets.CellMap.V_outer, `FatSingularSets.CellMap),
  (`FatSingularSets.CellMap.V_inner_of_gauge, `FatSingularSets.CellMap),
  (`FatSingularSets.CellMap.contDiffOn_V, `FatSingularSets.CellMap),
  (`FatSingularSets.PrescribedRadius.cell_profile, `FatSingularSets.PrescribedRadius),
  (`FatSingularSets.FarConeEstimate.coneError_secant_bound, `FatSingularSets.FarConeEstimate),
  (`FatSingularSets.MarkerDerivative.marker_derivative, `FatSingularSets.MarkerDerivative),
  (`FatSingularSets.MarkerLipschitz.markerBlocks_lipschitz, `FatSingularSets.MarkerLipschitz),
  (`FatSingularSets.PrescribedRadius.coneError_secant_bound, `FatSingularSets.PrescribedRadius),
  (`FatSingularSets.PrescribedRadius.gradient_before_rotation, `FatSingularSets.PrescribedRadius),
  (`FatSingularSets.RotationError.rotationError_bounds, `FatSingularSets.RotationError),
  (`FatSingularSets.PrescribedRadius.gradient_near_center, `FatSingularSets.PrescribedRadius),
  (`FatSingularSets.NearComparison.exists_uniformCellBounds, `FatSingularSets.CellComparisonComplete),
  (`FatSingularSets.NearComparison.exists_uniformCellBounds_above, `FatSingularSets.CellComparisonComplete),
  (`FatSingularSets.exists_cantor_contact_construction, `FatSingularSets.Construction),
  (`FatSingularSets.paperScaleChoice_iff, `FatSingularSets.PaperIteration),
  (`FatSingularSets.iteration_first_cells, `FatSingularSets.IterationSeries),
  (`FatSingularSets.CellMap.V_collar, `FatSingularSets.CellCollar),
  (`FatSingularSets.lintegral_iteratedFDeriv_iterationCorrection_three, `FatSingularSets.IterationSeries),
  (`FatSingularSets.iteratedFDeriv_iterationCorrection_wordMap, `FatSingularSets.IterationSeries),
  (`FatSingularSets.eLpNorm_top_iterationCorrection_pair, `FatSingularSets.IterationSupremum),
  (`FatSingularSets.eLpNorm_top_iteratedFDeriv_iterationCorrection, `FatSingularSets.IterationSupremum),
  (`FatSingularSets.euclideanDerivative_zero_norm, `FatSingularSets.EuclideanIterationNorms),
  (`FatSingularSets.euclideanDerivative_one_norm_sq, `FatSingularSets.EuclideanIterationNorms),
  (`FatSingularSets.euclideanDerivative_two_norm_sq, `FatSingularSets.EuclideanIterationNorms),
  (`FatSingularSets.euclidean_iteration_scaling, `FatSingularSets.EuclideanIterationNorms),
  (`FatSingularSets.CellMap.euclidean_cellIteration_scaling, `FatSingularSets.EuclideanIterationNorms),
  (`FatSingularSets.CellMap.full_cellIteration, `FatSingularSets.FullIteration),
  (`FatSingularSets.tendstoLocallyW2p_iterationProfile, `FatSingularSets.FullIteration),
  (`FatSingularSets.exists_full_cellIteration, `FatSingularSets.PaperIteration),
  (`FatSingularSets.cantorNested_eq_range, `FatSingularSets.CantorMeasure),
  (`FatSingularSets.hausdorff_measure_nested_cantor_pos_finite, `FatSingularSets.CantorMeasure),
  (`FatSingularSets.iteration_existsUnique_stoppingWord, `FatSingularSets.StoppingRegions),
  (`FatSingularSets.iteration_cantor_eq_iUnion, `FatSingularSets.StoppingRegions),
  (`FatSingularSets.iteration_cantor_subset_segment, `FatSingularSets.StoppingRegions),
  (`FatSingularSets.iteration_exterior_infDist_lower, `FatSingularSets.StoppingRegions),
  (`FatSingularSets.iteration_interior_infDist_bounds, `FatSingularSets.StoppingRegions),
  (`FatSingularSets.CellMap.contDiffOn_cellIterationLimit, `FatSingularSets.StoppingRegions),
  (`FatSingularSets.CellMap.hasFDerivAt_cellIterationLimit_stoppingWord, `FatSingularSets.StoppingRegions),
  (`FatSingularSets.iteration_gradient_growth, `FatSingularSets.IterationGradientGrowth),
  (`FatSingularSets.CellMap.packedGradient_cellIteration_crossScale, `FatSingularSets.CrossScaleComparison),
  (`FatSingularSets.CellMap.hasThreeDimensionalChart_cellIterationLiftedImage, `FatSingularSets.LiftedGradient),
  (`FatSingularSets.liftedGradientImage_closed_and_secant, `FatSingularSets.LiftedGradient),
  (`FatSingularSets.exists_smooth_contactExtension_of_quadraticForm, `FatSingularSets.SmoothContactExtension),
  (`FatSingularSets.exists_smooth_quadratic_extension, `FatSingularSets.ExtensionAndOscillation),
  (`FatSingularSets.cellIterationLimit_pointwise_sharpness, `FatSingularSets.IterationNonDifferentiability),
  (`FatSingularSets.cellIterationLimit_oscillation, `FatSingularSets.ExtensionAndOscillation),
  (`FatSingularSets.exists_nested_cantor_probability, `FatSingularSets.CantorMeasure),
  (`FatSingularSets.cantor_power_necessity, `FatSingularSets.CantorNecessity)
]

private def permittedAxioms : Array Name :=
  #[`propext, `Classical.choice, `Quot.sound]

private def moduleOwner (env : Environment) (decl : Name) : Option Name :=
  (env.getModuleIdxFor? decl).bind fun idx => env.header.moduleNames[idx.toNat]?

private structure Counts where
  modules : Nat := 0
  declarations : Nat := 0
  privateNames : Nat := 0
  deriving Inhabited

private def renderAxioms (axioms : Array Name) : String :=
  "[" ++ String.intercalate ", " (axioms.toList.map Name.toString) ++ "]"

private def references (info : ConstantInfo) : Array Name :=
  match info with
  | .quotInfo _ => #[]
  | .inductInfo val => val.type.getUsedConstants ++ val.ctors.toArray
  | _ => info.type.getUsedConstants ++
      ((info.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]

/-- Traverse the union of the declaration closures with a shared visited set.
    This checks every owned declaration without rewalking Mathlib for each one. -/
private def unexpectedDependencies (env : Environment) (owned : Array Name) : Array String := Id.run do
  let mut pending := owned
  let mut seen : NameSet := {}
  let mut errors : Array String := #[]
  while let some decl := pending.back? do
    pending := pending.pop
    if seen.contains decl then continue
    seen := seen.insert decl
    let some info := env.find? decl
      | errors := errors.push s!"Missing private-view declaration: {decl}"
        continue
    if let .axiomInfo _ := info then
      unless permittedAxioms.contains decl do
        let owner := (moduleOwner env decl).getD .anonymous
        errors := errors.push s!"{owner}: unexpected axiom {decl}"
    pending := pending ++ references info
  return errors

private def audit : CoreM UInt32 := do
  let env ← getEnv
  let mut errors : Array String := #[]
  let mut results : Array (Name × Array Name) := #[]
  for (decl, expectedModule) in proofRoots do
    match env.find? decl with
    | some (.thmInfo _) =>
      if moduleOwner env decl != some expectedModule then
        errors := errors.push s!"Unexpected owner for {decl}; expected {expectedModule}."
      let axioms ← collectAxioms decl
      results := results.push (decl, axioms)
      let unexpected := axioms.filter (!permittedAxioms.contains ·)
      unless unexpected.isEmpty do
        errors := errors.push s!"{decl} uses {renderAxioms unexpected}"
    | _ => errors := errors.push s!"Expected built theorem {decl} in {expectedModule}."
  let mut project : Counts := {}
  let mut vendor : Counts := {}
  let mut owned := #[]
  for h : idx in *...env.header.moduleData.size do
    let moduleName := env.header.moduleNames[idx]!
    let inProject := (`FatSingularSets).isPrefixOf moduleName
    let inVendor := (`DeGiorgi).isPrefixOf moduleName
    if !inProject && !inVendor then continue
    let mut counts := if inProject then project else vendor
    counts := { counts with modules := counts.modules + 1 }
    for info in env.header.moduleData[idx].constants do
      let decl := info.name
      owned := owned.push decl
      counts := { counts with
        declarations := counts.declarations + 1
        privateNames := counts.privateNames + if isPrivateName decl then 1 else 0 }
    if inProject then project := counts else vendor := counts
  if project.declarations == 0 then
    errors := errors.push "No project declarations were found."
  if vendor.declarations == 0 then
    errors := errors.push "No vendored DeGiorgi declarations were found."
  errors := errors ++ unexpectedDependencies env owned
  unless errors.isEmpty do
    for error in errors.qsort (· < ·) do
      IO.eprintln error
    return 1
  for (decl, axioms) in results do
    IO.println s!"{decl}: {renderAxioms axioms}"
  IO.println s!"FatSingularSets: {project.declarations} declarations in {project.modules} modules ({project.privateNames} private names)."
  IO.println s!"DeGiorgi: {vendor.declarations} declarations in {vendor.modules} modules ({vendor.privateNames} private names)."
  IO.println s!"PASS: {proofRoots.size} required theorem exports and all scanned declarations use only {renderAxioms permittedAxioms}."
  return 0

public def main (args : List String) : IO UInt32 := do
  unless args.isEmpty do
    IO.eprintln "Usage: lake env lean --run scripts/CheckProofAxioms.lean"
    return 2
  try
    initSearchPath (← Lean.findSysroot)
    let env ← importModules #[{ module := `FatSingularSets }] {} (level := .private)
    let ctx : Core.Context := {
      fileName := "CheckProofAxioms.lean"
      fileMap := default
      maxHeartbeats := 0
    }
    let (result, _) ← audit.toIO ctx { env := env.setExporting false }
    return result
  catch error =>
    IO.eprintln s!"Axiom audit failed: {error}"
    return 1
