# Proof module dependencies

[FatSingularSets.lean](FatSingularSets.lean) imports every project proof module. This table lists the direct project and vendored imports of each of those modules. A dash indicates a module with only external imports. The [full list](audit/imports.tsv) includes direct Mathlib imports. The [manuscript index](audit/SourceMap.md) links the mathematical claims to the proofs.

## Principal routes

* **Construction.** The homogeneous tensor cone leads to a cell comparison, iteration on a Cantor family, a smooth contact extension and the three-dimensional variational construction. Projection and sharp exponent necessity give Theorem 1.1.
* **Dimension.** Difference quotients, reverse Hölder estimates and Gehring self-improvement give higher differentiability. Excess decay, Hausdorff dimension estimates and the construction yield Corollary 1.2.
* **Regular set.** All-radii estimates and planar regularity yield locally Hölder gradients. Sobolev representatives, differentiation of stationarity and interior Schauder estimates give smoothness.
* **Additional assertions.** The joint sharpness, model threshold and full iteration modules check claims beyond the two main statement files.

## Direct imports

| Module in FatSingularSets | Project or vendor imports |
|---|---|
| [`AllDimensionsConstruction`](FatSingularSets/AllDimensionsConstruction.lean) | [`CompactCantorSlab`](FatSingularSets/CompactCantorSlab.lean), [`ProjectedContact`](FatSingularSets/ProjectedContact.lean), [`ProjectionSobolev`](FatSingularSets/ProjectionSobolev.lean), [`ThreeDimensionalMinimizer`](FatSingularSets/ThreeDimensionalMinimizer.lean) |
| [`AllRadii`](FatSingularSets/AllRadii.lean) | [`PartialRegularity`](FatSingularSets/PartialRegularity.lean) |
| [`AutonomousBootstrap`](FatSingularSets/AutonomousBootstrap.lean) | [`HessianRemainder`](FatSingularSets/HessianRemainder.lean), [`InteriorBootstrap`](FatSingularSets/InteriorBootstrap.lean) |
| [`BackgroundBounds`](FatSingularSets/BackgroundBounds.lean) | [`FarConeRepresentation`](FatSingularSets/FarConeRepresentation.lean), [`WarpDerivativeBounds`](FatSingularSets/WarpDerivativeBounds.lean) |
| [`BallPoincare`](FatSingularSets/BallPoincare.lean) | [`DeGiorgi.SobolevPoincare`](vendor/DeGiorgi/DeGiorgi/SobolevPoincare.lean), [`EnergyGap`](FatSingularSets/EnergyGap.lean), [`LowerBallIntegral`](FatSingularSets/LowerBallIntegral.lean) |
| [`CampanatoHolder`](FatSingularSets/CampanatoHolder.lean) | [`CampanatoRepresentative`](FatSingularSets/CampanatoRepresentative.lean) |
| [`CampanatoRepresentative`](FatSingularSets/CampanatoRepresentative.lean) | [`ExcessIteration`](FatSingularSets/ExcessIteration.lean) |
| [`CantorCoding`](FatSingularSets/CantorCoding.lean) | [`HausdorffMeasure`](FatSingularSets/HausdorffMeasure.lean), [`IterationScales`](FatSingularSets/IterationScales.lean) |
| [`CantorMeasure`](FatSingularSets/CantorMeasure.lean) | [`CantorCoding`](FatSingularSets/CantorCoding.lean) |
| [`CantorNecessity`](FatSingularSets/CantorNecessity.lean) | [`BallPoincare`](FatSingularSets/BallPoincare.lean), [`CompactCantorSlab`](FatSingularSets/CompactCantorSlab.lean), [`ProductHausdorff`](FatSingularSets/ProductHausdorff.lean) |
| [`CellCollar`](FatSingularSets/CellCollar.lean) | [`CellGluing`](FatSingularSets/CellGluing.lean), [`CellMap`](FatSingularSets/CellMap.lean), [`GaugeIteration`](FatSingularSets/GaugeIteration.lean), [`IterationSeries`](FatSingularSets/IterationSeries.lean) |
| [`CellComparisonComplete`](FatSingularSets/CellComparisonComplete.lean) | [`GaugeFreezeError`](FatSingularSets/GaugeFreezeError.lean), [`UniformCellBounds`](FatSingularSets/UniformCellBounds.lean) |
| [`CellCutoff`](FatSingularSets/CellCutoff.lean) | [`CantorMeasure`](FatSingularSets/CantorMeasure.lean) |
| [`CellGluing`](FatSingularSets/CellGluing.lean) | — |
| [`CellMap`](FatSingularSets/CellMap.lean) | [`CellCutoff`](FatSingularSets/CellCutoff.lean), [`CellQuadratic`](FatSingularSets/CellQuadratic.lean), [`GaugeGeometry`](FatSingularSets/GaugeGeometry.lean), [`WarpedGauge`](FatSingularSets/WarpedGauge.lean) |
| [`CellNull`](FatSingularSets/CellNull.lean) | [`CellQuadratic`](FatSingularSets/CellQuadratic.lean), [`NullLagrangian`](FatSingularSets/NullLagrangian.lean) |
| [`CellParameterChoice`](FatSingularSets/CellParameterChoice.lean) | [`CellSize`](FatSingularSets/CellSize.lean), [`DistinctCenterComparison`](FatSingularSets/DistinctCenterComparison.lean) |
| [`CellQuadratic`](FatSingularSets/CellQuadratic.lean) | [`ConeComparison`](FatSingularSets/ConeComparison.lean) |
| [`CellSize`](FatSingularSets/CellSize.lean) | [`FarComparison`](FatSingularSets/FarComparison.lean), [`NearComparison`](FatSingularSets/NearComparison.lean) |
| [`ClosedGradientImage`](FatSingularSets/ClosedGradientImage.lean) | — |
| [`CollarPromotion`](FatSingularSets/CollarPromotion.lean) | [`LiftedGradient`](FatSingularSets/LiftedGradient.lean), [`NearComparison`](FatSingularSets/NearComparison.lean) |
| [`CompactCantorSlab`](FatSingularSets/CompactCantorSlab.lean) | [`ProjectionLift`](FatSingularSets/ProjectionLift.lean), [`StoppingRegions`](FatSingularSets/StoppingRegions.lean) |
| [`ConeComparison`](FatSingularSets/ConeComparison.lean) | [`ConeIdentity`](FatSingularSets/ConeIdentity.lean) |
| [`ConeIdentity`](FatSingularSets/ConeIdentity.lean) | [`ConePairing`](FatSingularSets/ConePairing.lean) |
| [`ConeKernel`](FatSingularSets/ConeKernel.lean) | — |
| [`ConeObstruction`](FatSingularSets/ConeObstruction.lean) | [`ConeIdentity`](FatSingularSets/ConeIdentity.lean) |
| [`ConePairing`](FatSingularSets/ConePairing.lean) | [`ConeKernel`](FatSingularSets/ConeKernel.lean), [`ModelMap`](FatSingularSets/ModelMap.lean) |
| [`Construction`](FatSingularSets/Construction.lean) | [`CellComparisonComplete`](FatSingularSets/CellComparisonComplete.lean), [`IterationHolder`](FatSingularSets/IterationHolder.lean), [`IterationNonDifferentiability`](FatSingularSets/IterationNonDifferentiability.lean), [`IterationParameterChoice`](FatSingularSets/IterationParameterChoice.lean) |
| [`ContactChart`](FatSingularSets/ContactChart.lean) | [`ContactEnvelope`](FatSingularSets/ContactEnvelope.lean) |
| [`ContactEnvelope`](FatSingularSets/ContactEnvelope.lean) | [`MoreauEnvelope`](FatSingularSets/MoreauEnvelope.lean), [`QuadraticContact`](FatSingularSets/QuadraticContact.lean) |
| [`ContactFirstJet`](FatSingularSets/ContactFirstJet.lean) | [`ContactChart`](FatSingularSets/ContactChart.lean), [`ProximalSmooth`](FatSingularSets/ProximalSmooth.lean), [`QuadraticShift`](FatSingularSets/QuadraticShift.lean), [`SmoothCurvature`](FatSingularSets/SmoothCurvature.lean) |
| [`ConvexMollifier`](FatSingularSets/ConvexMollifier.lean) | [`SmoothCurvature`](FatSingularSets/SmoothCurvature.lean) |
| [`ConvexSmoothing`](FatSingularSets/ConvexSmoothing.lean) | [`ConvexMollifier`](FatSingularSets/ConvexMollifier.lean), [`PartitionHessian`](FatSingularSets/PartitionHessian.lean) |
| [`CrossScaleComparison`](FatSingularSets/CrossScaleComparison.lean) | [`CollarPromotion`](FatSingularSets/CollarPromotion.lean) |
| [`DifferenceQuotient`](FatSingularSets/DifferenceQuotient.lean) | [`LocalStationarity`](FatSingularSets/LocalStationarity.lean), [`SobolevClosure`](FatSingularSets/SobolevClosure.lean), [`SobolevMollification`](FatSingularSets/SobolevMollification.lean) |
| [`DimensionRealization`](FatSingularSets/DimensionRealization.lean) | [`AllDimensionsConstruction`](FatSingularSets/AllDimensionsConstruction.lean), [`DimensionSupremum`](FatSingularSets/DimensionSupremum.lean), [`LocalMinimality`](FatSingularSets/LocalMinimality.lean) |
| [`DimensionSupremum`](FatSingularSets/DimensionSupremum.lean) | — |
| [`DirichletMinimality`](FatSingularSets/DirichletMinimality.lean) | [`DirichletPoincare`](FatSingularSets/DirichletPoincare.lean), [`EnergyGap`](FatSingularSets/EnergyGap.lean) |
| [`DirichletPoincare`](FatSingularSets/DirichletPoincare.lean) | [`Variational`](FatSingularSets/Variational.lean) |
| [`DistinctCenterComparison`](FatSingularSets/DistinctCenterComparison.lean) | [`NearComparison`](FatSingularSets/NearComparison.lean) |
| [`EnergyGap`](FatSingularSets/EnergyGap.lean) | [`StrongConvexity`](FatSingularSets/StrongConvexity.lean), [`Variational`](FatSingularSets/Variational.lean) |
| [`EuclideanIterationNorms`](FatSingularSets/EuclideanIterationNorms.lean) | [`CellCollar`](FatSingularSets/CellCollar.lean), [`IterationSupremum`](FatSingularSets/IterationSupremum.lean) |
| [`ExcessIteration`](FatSingularSets/ExcessIteration.lean) | [`SingularDensity`](FatSingularSets/SingularDensity.lean) |
| [`ExtensionAndOscillation`](FatSingularSets/ExtensionAndOscillation.lean) | [`IterationNonDifferentiability`](FatSingularSets/IterationNonDifferentiability.lean), [`SmoothContactExtension`](FatSingularSets/SmoothContactExtension.lean) |
| [`ExteriorComparison`](FatSingularSets/ExteriorComparison.lean) | [`FarComparison`](FatSingularSets/FarComparison.lean) |
| [`FarCellSize`](FatSingularSets/FarCellSize.lean) | [`CellSize`](FatSingularSets/CellSize.lean), [`ContactChart`](FatSingularSets/ContactChart.lean), [`ExteriorComparison`](FatSingularSets/ExteriorComparison.lean) |
| [`FarComparison`](FatSingularSets/FarComparison.lean) | [`NearComparison`](FatSingularSets/NearComparison.lean) |
| [`FarConeAssembly`](FatSingularSets/FarConeAssembly.lean) | [`FarConeRepresentation`](FatSingularSets/FarConeRepresentation.lean) |
| [`FarConeEstimate`](FatSingularSets/FarConeEstimate.lean) | [`FarConeAssembly`](FatSingularSets/FarConeAssembly.lean), [`GaugeFreezeError`](FatSingularSets/GaugeFreezeError.lean), [`GaugeWarpError`](FatSingularSets/GaugeWarpError.lean) |
| [`FarConeRepresentation`](FatSingularSets/FarConeRepresentation.lean) | [`FarComparison`](FatSingularSets/FarComparison.lean) |
| [`Frozen.Corollary12`](FatSingularSets/Frozen/Corollary12.lean) | [`DimensionRealization`](FatSingularSets/DimensionRealization.lean), [`PartialRegularity`](FatSingularSets/PartialRegularity.lean) |
| [`Frozen.Theorem11`](FatSingularSets/Frozen/Theorem11.lean) | [`AllDimensionsConstruction`](FatSingularSets/AllDimensionsConstruction.lean), [`BallPoincare`](FatSingularSets/BallPoincare.lean) |
| [`FrozenComparison`](FatSingularSets/FrozenComparison.lean) | [`HessianRemainder`](FatSingularSets/HessianRemainder.lean), [`LinearComparisonError`](FatSingularSets/LinearComparisonError.lean), [`NullStationarity`](FatSingularSets/NullStationarity.lean) |
| [`FullIteration`](FatSingularSets/FullIteration.lean) | [`IterationHolder`](FatSingularSets/IterationHolder.lean), [`IterationSobolevScale`](FatSingularSets/IterationSobolevScale.lean), [`StoppingRegions`](FatSingularSets/StoppingRegions.lean) |
| [`FullNullLagrangian`](FatSingularSets/FullNullLagrangian.lean) | [`DifferenceQuotient`](FatSingularSets/DifferenceQuotient.lean), [`NullLagrangian`](FatSingularSets/NullLagrangian.lean), [`StationarityDensity`](FatSingularSets/StationarityDensity.lean) |
| [`GaugeDiffeomorphism`](FatSingularSets/GaugeDiffeomorphism.lean) | [`InverseGaugeDerivative`](FatSingularSets/InverseGaugeDerivative.lean) |
| [`GaugeFreezeError`](FatSingularSets/GaugeFreezeError.lean) | [`BackgroundBounds`](FatSingularSets/BackgroundBounds.lean), [`InverseGaugeDerivative`](FatSingularSets/InverseGaugeDerivative.lean) |
| [`GaugeGeometry`](FatSingularSets/GaugeGeometry.lean) | [`CellCutoff`](FatSingularSets/CellCutoff.lean) |
| [`GaugeIteration`](FatSingularSets/GaugeIteration.lean) | [`CellMap`](FatSingularSets/CellMap.lean), [`IterationScales`](FatSingularSets/IterationScales.lean) |
| [`GaugeWarpError`](FatSingularSets/GaugeWarpError.lean) | [`FarConeRepresentation`](FatSingularSets/FarConeRepresentation.lean), [`InverseGaugeDerivative`](FatSingularSets/InverseGaugeDerivative.lean), [`WarpDerivativeBounds`](FatSingularSets/WarpDerivativeBounds.lean) |
| [`GehringApplication`](FatSingularSets/GehringApplication.lean) | [`GehringGradient`](FatSingularSets/GehringGradient.lean), [`GehringImprovement`](FatSingularSets/GehringImprovement.lean), [`GehringTail`](FatSingularSets/GehringTail.lean) |
| [`GehringCovering`](FatSingularSets/GehringCovering.lean) | — |
| [`GehringGradient`](FatSingularSets/GehringGradient.lean) | [`ExcessIteration`](FatSingularSets/ExcessIteration.lean), [`ReverseHolder`](FatSingularSets/ReverseHolder.lean) |
| [`GehringImprovement`](FatSingularSets/GehringImprovement.lean) | [`GehringRadii`](FatSingularSets/GehringRadii.lean), [`Variational`](FatSingularSets/Variational.lean) |
| [`GehringIteration`](FatSingularSets/GehringIteration.lean) | — |
| [`GehringRadii`](FatSingularSets/GehringRadii.lean) | [`GehringIteration`](FatSingularSets/GehringIteration.lean) |
| [`GehringTail`](FatSingularSets/GehringTail.lean) | [`CampanatoRepresentative`](FatSingularSets/CampanatoRepresentative.lean), [`GehringCovering`](FatSingularSets/GehringCovering.lean), [`Variational`](FatSingularSets/Variational.lean) |
| [`HausdorffMeasure`](FatSingularSets/HausdorffMeasure.lean) | — |
| [`HessianRemainder`](FatSingularSets/HessianRemainder.lean) | [`LocalStationarity`](FatSingularSets/LocalStationarity.lean) |
| [`HigherIntegrability`](FatSingularSets/HigherIntegrability.lean) | [`ReverseHolder`](FatSingularSets/ReverseHolder.lean) |
| [`HolderDerivatives`](FatSingularSets/HolderDerivatives.lean) | — |
| [`InteriorBootstrap`](FatSingularSets/InteriorBootstrap.lean) | [`HolderDerivatives`](FatSingularSets/HolderDerivatives.lean), [`LinearInteriorW22`](FatSingularSets/LinearInteriorW22.lean), [`Linearization`](FatSingularSets/Linearization.lean), [`RegularRepresentative`](FatSingularSets/RegularRepresentative.lean) |
| [`InteriorExcessPower`](FatSingularSets/InteriorExcessPower.lean) | [`BallPoincare`](FatSingularSets/BallPoincare.lean) |
| [`InverseGaugeDerivative`](FatSingularSets/InverseGaugeDerivative.lean) | [`CellMap`](FatSingularSets/CellMap.lean) |
| [`IterationContact`](FatSingularSets/IterationContact.lean) | [`CrossScaleComparison`](FatSingularSets/CrossScaleComparison.lean), [`IterationGradientGrowth`](FatSingularSets/IterationGradientGrowth.lean), [`SingleCellComparison`](FatSingularSets/SingleCellComparison.lean), [`SmoothContactExtension`](FatSingularSets/SmoothContactExtension.lean) |
| [`IterationGradientGrowth`](FatSingularSets/IterationGradientGrowth.lean) | [`CellSize`](FatSingularSets/CellSize.lean), [`CollarPromotion`](FatSingularSets/CollarPromotion.lean) |
| [`IterationHolder`](FatSingularSets/IterationHolder.lean) | [`LiftedGradient`](FatSingularSets/LiftedGradient.lean) |
| [`IterationNonDifferentiability`](FatSingularSets/IterationNonDifferentiability.lean) | [`PointwiseHolder`](FatSingularSets/PointwiseHolder.lean), [`StoppingRegions`](FatSingularSets/StoppingRegions.lean) |
| [`IterationParameterChoice`](FatSingularSets/IterationParameterChoice.lean) | [`IterationContact`](FatSingularSets/IterationContact.lean) |
| [`IterationScales`](FatSingularSets/IterationScales.lean) | — |
| [`IterationSeries`](FatSingularSets/IterationSeries.lean) | [`CantorMeasure`](FatSingularSets/CantorMeasure.lean), [`SobolevClosure`](FatSingularSets/SobolevClosure.lean) |
| [`IterationSobolevScale`](FatSingularSets/IterationSobolevScale.lean) | [`IterationScales`](FatSingularSets/IterationScales.lean) |
| [`IterationSupremum`](FatSingularSets/IterationSupremum.lean) | [`IterationSeries`](FatSingularSets/IterationSeries.lean) |
| [`JointSharpness`](FatSingularSets/JointSharpness.lean) | [`AllDimensionsConstruction`](FatSingularSets/AllDimensionsConstruction.lean), [`BallPoincare`](FatSingularSets/BallPoincare.lean), [`NoLebesguePoints`](FatSingularSets/NoLebesguePoints.lean) |
| [`LiftIntegrand`](FatSingularSets/LiftIntegrand.lean) | [`LocalStationarity`](FatSingularSets/LocalStationarity.lean), [`ProductHausdorff`](FatSingularSets/ProductHausdorff.lean), [`SmoothCurvature`](FatSingularSets/SmoothCurvature.lean) |
| [`LiftedCoordinates`](FatSingularSets/LiftedCoordinates.lean) | [`LiftedGradient`](FatSingularSets/LiftedGradient.lean), [`LocalStationarity`](FatSingularSets/LocalStationarity.lean), [`NullStationarity`](FatSingularSets/NullStationarity.lean) |
| [`LiftedGradient`](FatSingularSets/LiftedGradient.lean) | [`CellNull`](FatSingularSets/CellNull.lean), [`ClosedGradientImage`](FatSingularSets/ClosedGradientImage.lean), [`ContactChart`](FatSingularSets/ContactChart.lean), [`StoppingRegions`](FatSingularSets/StoppingRegions.lean) |
| [`LinearComparison`](FatSingularSets/LinearComparison.lean) | [`DirichletMinimality`](FatSingularSets/DirichletMinimality.lean), [`LocalStationarity`](FatSingularSets/LocalStationarity.lean), [`PlanarDirichletPoincare`](FatSingularSets/PlanarDirichletPoincare.lean), [`SobolevClosure`](FatSingularSets/SobolevClosure.lean) |
| [`LinearComparisonError`](FatSingularSets/LinearComparisonError.lean) | [`LinearComparison`](FatSingularSets/LinearComparison.lean), [`LinearSystem`](FatSingularSets/LinearSystem.lean) |
| [`LinearInteriorW22`](FatSingularSets/LinearInteriorW22.lean) | [`WeakDifferentiability`](FatSingularSets/WeakDifferentiability.lean) |
| [`LinearSchauder`](FatSingularSets/LinearSchauder.lean) | [`LinearComparisonError`](FatSingularSets/LinearComparisonError.lean), [`LinearSystemExcess`](FatSingularSets/LinearSystemExcess.lean), [`LinearSystemScaling`](FatSingularSets/LinearSystemScaling.lean), [`MatrixRegularity`](FatSingularSets/MatrixRegularity.lean), [`NullStationarity`](FatSingularSets/NullStationarity.lean) |
| [`LinearSchauderHolder`](FatSingularSets/LinearSchauderHolder.lean) | [`CampanatoHolder`](FatSingularSets/CampanatoHolder.lean), [`LinearSchauder`](FatSingularSets/LinearSchauder.lean), [`SchauderIteration`](FatSingularSets/SchauderIteration.lean) |
| [`LinearSystem`](FatSingularSets/LinearSystem.lean) | [`DifferenceQuotient`](FatSingularSets/DifferenceQuotient.lean) |
| [`LinearSystemDerivatives`](FatSingularSets/LinearSystemDerivatives.lean) | [`LinearSystem`](FatSingularSets/LinearSystem.lean) |
| [`LinearSystemEnergy`](FatSingularSets/LinearSystemEnergy.lean) | [`LinearSystemDerivatives`](FatSingularSets/LinearSystemDerivatives.lean) |
| [`LinearSystemExcess`](FatSingularSets/LinearSystemExcess.lean) | [`ExcessIteration`](FatSingularSets/ExcessIteration.lean) |
| [`LinearSystemMollify`](FatSingularSets/LinearSystemMollify.lean) | [`LinearSystem`](FatSingularSets/LinearSystem.lean) |
| [`LinearSystemOscillation`](FatSingularSets/LinearSystemOscillation.lean) | [`LinearSystemEnergy`](FatSingularSets/LinearSystemEnergy.lean), [`LinearSystemPointwise`](FatSingularSets/LinearSystemPointwise.lean) |
| [`LinearSystemPointwise`](FatSingularSets/LinearSystemPointwise.lean) | [`LinearSystem`](FatSingularSets/LinearSystem.lean) |
| [`LinearSystemScaling`](FatSingularSets/LinearSystemScaling.lean) | [`LinearSystemWeakOscillation`](FatSingularSets/LinearSystemWeakOscillation.lean) |
| [`LinearSystemWeakOscillation`](FatSingularSets/LinearSystemWeakOscillation.lean) | [`LinearSystemExcess`](FatSingularSets/LinearSystemExcess.lean), [`LinearSystemMollify`](FatSingularSets/LinearSystemMollify.lean), [`LinearSystemOscillation`](FatSingularSets/LinearSystemOscillation.lean) |
| [`Linearization`](FatSingularSets/Linearization.lean) | [`WeakFluxDerivative`](FatSingularSets/WeakFluxDerivative.lean) |
| [`LocalHigherDifferentiability`](FatSingularSets/LocalHigherDifferentiability.lean) | [`GehringApplication`](FatSingularSets/GehringApplication.lean), [`HigherIntegrability`](FatSingularSets/HigherIntegrability.lean), [`SingularDimension`](FatSingularSets/SingularDimension.lean), [`WeakDifferentiability`](FatSingularSets/WeakDifferentiability.lean) |
| [`LocalMinimality`](FatSingularSets/LocalMinimality.lean) | [`EnergyGap`](FatSingularSets/EnergyGap.lean) |
| [`LocalStationarity`](FatSingularSets/LocalStationarity.lean) | [`EnergyGap`](FatSingularSets/EnergyGap.lean), [`StationarityDensity`](FatSingularSets/StationarityDensity.lean) |
| [`LowerBallIntegral`](FatSingularSets/LowerBallIntegral.lean) | [`ProductHausdorff`](FatSingularSets/ProductHausdorff.lean), [`SharpExponent`](FatSingularSets/SharpExponent.lean), [`Variational`](FatSingularSets/Variational.lean) |
| [`MarkerComparison`](FatSingularSets/MarkerComparison.lean) | [`CellCutoff`](FatSingularSets/CellCutoff.lean), [`CellQuadratic`](FatSingularSets/CellQuadratic.lean) |
| [`MarkerDerivative`](FatSingularSets/MarkerDerivative.lean) | [`CellMap`](FatSingularSets/CellMap.lean), [`CellNull`](FatSingularSets/CellNull.lean), [`GaugeGeometry`](FatSingularSets/GaugeGeometry.lean), [`MarkerComparison`](FatSingularSets/MarkerComparison.lean) |
| [`MarkerLipschitz`](FatSingularSets/MarkerLipschitz.lean) | [`MarkerComparison`](FatSingularSets/MarkerComparison.lean) |
| [`MatrixPowerGain`](FatSingularSets/MatrixPowerGain.lean) | [`LinearSystemEnergy`](FatSingularSets/LinearSystemEnergy.lean), [`MatrixRegularity`](FatSingularSets/MatrixRegularity.lean) |
| [`MatrixRegularity`](FatSingularSets/MatrixRegularity.lean) | [`CampanatoRepresentative`](FatSingularSets/CampanatoRepresentative.lean), [`DirichletMinimality`](FatSingularSets/DirichletMinimality.lean), [`SingularDimension`](FatSingularSets/SingularDimension.lean) |
| [`ModelHomogeneity`](FatSingularSets/ModelHomogeneity.lean) | [`ModelMap`](FatSingularSets/ModelMap.lean) |
| [`ModelMap`](FatSingularSets/ModelMap.lean) | [`SymmetricTensors`](FatSingularSets/SymmetricTensors.lean) |
| [`ModelOrderLimit`](FatSingularSets/ModelOrderLimit.lean) | [`ConeComparison`](FatSingularSets/ConeComparison.lean) |
| [`ModelSobolev`](FatSingularSets/ModelSobolev.lean) | [`ModelSobolevBounds`](FatSingularSets/ModelSobolevBounds.lean), [`ModelSobolevNecessity`](FatSingularSets/ModelSobolevNecessity.lean), [`WeakDerivative`](FatSingularSets/WeakDerivative.lean) |
| [`ModelSobolevBounds`](FatSingularSets/ModelSobolevBounds.lean) | [`ModelMap`](FatSingularSets/ModelMap.lean) |
| [`ModelSobolevNecessity`](FatSingularSets/ModelSobolevNecessity.lean) | [`ModelSobolevBounds`](FatSingularSets/ModelSobolevBounds.lean), [`WeakDerivative`](FatSingularSets/WeakDerivative.lean) |
| [`MoreauEnvelope`](FatSingularSets/MoreauEnvelope.lean) | — |
| [`NearComparison`](FatSingularSets/NearComparison.lean) | [`MarkerLipschitz`](FatSingularSets/MarkerLipschitz.lean), [`QuadraticPerturbation`](FatSingularSets/QuadraticPerturbation.lean), [`RotationDerivative`](FatSingularSets/RotationDerivative.lean) |
| [`NoLebesguePoints`](FatSingularSets/NoLebesguePoints.lean) | [`EnergyGap`](FatSingularSets/EnergyGap.lean), [`ProjectionLift`](FatSingularSets/ProjectionLift.lean) |
| [`NonlinearExcess`](FatSingularSets/NonlinearExcess.lean) | [`FrozenComparison`](FatSingularSets/FrozenComparison.lean), [`LinearSystemExcess`](FatSingularSets/LinearSystemExcess.lean), [`LinearSystemScaling`](FatSingularSets/LinearSystemScaling.lean), [`MatrixRegularity`](FatSingularSets/MatrixRegularity.lean) |
| [`NullDirectSum`](FatSingularSets/NullDirectSum.lean) | [`FullNullLagrangian`](FatSingularSets/FullNullLagrangian.lean) |
| [`NullLagrangian`](FatSingularSets/NullLagrangian.lean) | [`Variational`](FatSingularSets/Variational.lean) |
| [`NullStationarity`](FatSingularSets/NullStationarity.lean) | [`DirichletMinimality`](FatSingularSets/DirichletMinimality.lean), [`NullLagrangian`](FatSingularSets/NullLagrangian.lean), [`StationarityDensity`](FatSingularSets/StationarityDensity.lean) |
| [`PaperIteration`](FatSingularSets/PaperIteration.lean) | [`CellComparisonComplete`](FatSingularSets/CellComparisonComplete.lean), [`EuclideanIterationNorms`](FatSingularSets/EuclideanIterationNorms.lean), [`ExtensionAndOscillation`](FatSingularSets/ExtensionAndOscillation.lean), [`FullIteration`](FatSingularSets/FullIteration.lean), [`IterationParameterChoice`](FatSingularSets/IterationParameterChoice.lean) |
| [`PartialRegularity`](FatSingularSets/PartialRegularity.lean) | [`InteriorExcessPower`](FatSingularSets/InteriorExcessPower.lean), [`LocalHigherDifferentiability`](FatSingularSets/LocalHigherDifferentiability.lean), [`MatrixPowerGain`](FatSingularSets/MatrixPowerGain.lean), [`NonlinearExcess`](FatSingularSets/NonlinearExcess.lean) |
| [`PartitionHessian`](FatSingularSets/PartitionHessian.lean) | [`SmoothCurvature`](FatSingularSets/SmoothCurvature.lean) |
| [`PlanarDirichletPoincare`](FatSingularSets/PlanarDirichletPoincare.lean) | [`DirichletPoincare`](FatSingularSets/DirichletPoincare.lean) |
| [`PlanarRegularity`](FatSingularSets/PlanarRegularity.lean) | [`AllRadii`](FatSingularSets/AllRadii.lean) |
| [`PointwiseHolder`](FatSingularSets/PointwiseHolder.lean) | [`SecondDifference`](FatSingularSets/SecondDifference.lean) |
| [`PositiveEvenOrder`](FatSingularSets/PositiveEvenOrder.lean) | [`ConeIdentity`](FatSingularSets/ConeIdentity.lean), [`ConeObstruction`](FatSingularSets/ConeObstruction.lean), [`ConePairing`](FatSingularSets/ConePairing.lean) |
| [`PrescribedRadius`](FatSingularSets/PrescribedRadius.lean) | [`ExteriorComparison`](FatSingularSets/ExteriorComparison.lean), [`FarConeEstimate`](FatSingularSets/FarConeEstimate.lean), [`GaugeDiffeomorphism`](FatSingularSets/GaugeDiffeomorphism.lean), [`GaugeWarpError`](FatSingularSets/GaugeWarpError.lean), [`RotationDerivative`](FatSingularSets/RotationDerivative.lean) |
| [`ProductHausdorff`](FatSingularSets/ProductHausdorff.lean) | [`CantorMeasure`](FatSingularSets/CantorMeasure.lean) |
| [`ProjectedContact`](FatSingularSets/ProjectedContact.lean) | [`LiftIntegrand`](FatSingularSets/LiftIntegrand.lean), [`LiftedCoordinates`](FatSingularSets/LiftedCoordinates.lean), [`ProjectionLift`](FatSingularSets/ProjectionLift.lean) |
| [`ProjectionLift`](FatSingularSets/ProjectionLift.lean) | [`ProductHausdorff`](FatSingularSets/ProductHausdorff.lean), [`Variational`](FatSingularSets/Variational.lean) |
| [`ProjectionSobolev`](FatSingularSets/ProjectionSobolev.lean) | [`ProjectionLift`](FatSingularSets/ProjectionLift.lean) |
| [`ProximalSmooth`](FatSingularSets/ProximalSmooth.lean) | [`MoreauEnvelope`](FatSingularSets/MoreauEnvelope.lean) |
| [`QuadraticContact`](FatSingularSets/QuadraticContact.lean) | [`QuadraticPerturbation`](FatSingularSets/QuadraticPerturbation.lean) |
| [`QuadraticPerturbation`](FatSingularSets/QuadraticPerturbation.lean) | — |
| [`QuadraticShift`](FatSingularSets/QuadraticShift.lean) | — |
| [`RegularHolder`](FatSingularSets/RegularHolder.lean) | [`CampanatoHolder`](FatSingularSets/CampanatoHolder.lean), [`PlanarRegularity`](FatSingularSets/PlanarRegularity.lean) |
| [`RegularRepresentative`](FatSingularSets/RegularRepresentative.lean) | [`LinearSystemMollify`](FatSingularSets/LinearSystemMollify.lean) |
| [`RegularSmoothness`](FatSingularSets/RegularSmoothness.lean) | [`AutonomousBootstrap`](FatSingularSets/AutonomousBootstrap.lean), [`RegularHolder`](FatSingularSets/RegularHolder.lean), [`SchauderFlux`](FatSingularSets/SchauderFlux.lean), [`UniformRatio`](FatSingularSets/UniformRatio.lean) |
| [`ReverseHolder`](FatSingularSets/ReverseHolder.lean) | [`BallPoincare`](FatSingularSets/BallPoincare.lean), [`WeakDifferentiability`](FatSingularSets/WeakDifferentiability.lean) |
| [`RotationDerivative`](FatSingularSets/RotationDerivative.lean) | [`CellMap`](FatSingularSets/CellMap.lean), [`CellNull`](FatSingularSets/CellNull.lean), [`MarkerDerivative`](FatSingularSets/MarkerDerivative.lean), [`RotationError`](FatSingularSets/RotationError.lean) |
| [`RotationError`](FatSingularSets/RotationError.lean) | [`CellCutoff`](FatSingularSets/CellCutoff.lean), [`CellQuadratic`](FatSingularSets/CellQuadratic.lean) |
| [`SchauderFlux`](FatSingularSets/SchauderFlux.lean) | [`HolderDerivatives`](FatSingularSets/HolderDerivatives.lean), [`LinearSchauderHolder`](FatSingularSets/LinearSchauderHolder.lean), [`WeakFluxDerivative`](FatSingularSets/WeakFluxDerivative.lean) |
| [`SchauderIteration`](FatSingularSets/SchauderIteration.lean) | [`ExcessIteration`](FatSingularSets/ExcessIteration.lean) |
| [`SecondDifference`](FatSingularSets/SecondDifference.lean) | — |
| [`SharpExponent`](FatSingularSets/SharpExponent.lean) | [`DimensionSupremum`](FatSingularSets/DimensionSupremum.lean) |
| [`SharpnessRemarks`](FatSingularSets/SharpnessRemarks.lean) | [`AllDimensionsConstruction`](FatSingularSets/AllDimensionsConstruction.lean) |
| [`SingleCellComparison`](FatSingularSets/SingleCellComparison.lean) | [`FarCellSize`](FatSingularSets/FarCellSize.lean) |
| [`SingularDensity`](FatSingularSets/SingularDensity.lean) | [`DimensionSupremum`](FatSingularSets/DimensionSupremum.lean) |
| [`SingularDimension`](FatSingularSets/SingularDimension.lean) | [`BallPoincare`](FatSingularSets/BallPoincare.lean), [`CampanatoRepresentative`](FatSingularSets/CampanatoRepresentative.lean) |
| [`SingularSetIdentification`](FatSingularSets/SingularSetIdentification.lean) | [`Variational`](FatSingularSets/Variational.lean) |
| [`SmoothContactExtension`](FatSingularSets/SmoothContactExtension.lean) | [`ContactFirstJet`](FatSingularSets/ContactFirstJet.lean), [`ConvexSmoothing`](FatSingularSets/ConvexSmoothing.lean) |
| [`SmoothCurvature`](FatSingularSets/SmoothCurvature.lean) | — |
| [`SobolevClosure`](FatSingularSets/SobolevClosure.lean) | [`WeakDerivative`](FatSingularSets/WeakDerivative.lean) |
| [`SobolevMollification`](FatSingularSets/SobolevMollification.lean) | [`WeakDerivative`](FatSingularSets/WeakDerivative.lean) |
| [`StationarityDensity`](FatSingularSets/StationarityDensity.lean) | [`EnergyGap`](FatSingularSets/EnergyGap.lean) |
| [`StoppingRegions`](FatSingularSets/StoppingRegions.lean) | [`CellCollar`](FatSingularSets/CellCollar.lean), [`IterationSeries`](FatSingularSets/IterationSeries.lean) |
| [`StrongConvexity`](FatSingularSets/StrongConvexity.lean) | — |
| [`SymmetricTensors`](FatSingularSets/SymmetricTensors.lean) | — |
| [`ThreeDimensionalMinimizer`](FatSingularSets/ThreeDimensionalMinimizer.lean) | [`Construction`](FatSingularSets/Construction.lean), [`LiftedCoordinates`](FatSingularSets/LiftedCoordinates.lean), [`ProjectionLift`](FatSingularSets/ProjectionLift.lean), [`SingularSetIdentification`](FatSingularSets/SingularSetIdentification.lean) |
| [`TranslationBound`](FatSingularSets/TranslationBound.lean) | [`DifferenceQuotient`](FatSingularSets/DifferenceQuotient.lean) |
| [`UniformCellBounds`](FatSingularSets/UniformCellBounds.lean) | [`CellParameterChoice`](FatSingularSets/CellParameterChoice.lean), [`FarConeAssembly`](FatSingularSets/FarConeAssembly.lean), [`GaugeWarpError`](FatSingularSets/GaugeWarpError.lean), [`SingleCellComparison`](FatSingularSets/SingleCellComparison.lean) |
| [`UniformRatio`](FatSingularSets/UniformRatio.lean) | [`PlanarRegularity`](FatSingularSets/PlanarRegularity.lean) |
| [`Variational`](FatSingularSets/Variational.lean) | [`WeakDerivative`](FatSingularSets/WeakDerivative.lean) |
| [`WarpBounds`](FatSingularSets/WarpBounds.lean) | [`PrescribedRadius`](FatSingularSets/PrescribedRadius.lean), [`WarpDerivativeBounds`](FatSingularSets/WarpDerivativeBounds.lean) |
| [`WarpDerivativeBounds`](FatSingularSets/WarpDerivativeBounds.lean) | [`CellMap`](FatSingularSets/CellMap.lean) |
| [`WarpedGauge`](FatSingularSets/WarpedGauge.lean) | [`ModelMap`](FatSingularSets/ModelMap.lean) |
| [`WeakChainRule`](FatSingularSets/WeakChainRule.lean) | [`LinearSystemMollify`](FatSingularSets/LinearSystemMollify.lean), [`SobolevClosure`](FatSingularSets/SobolevClosure.lean) |
| [`WeakDerivative`](FatSingularSets/WeakDerivative.lean) | — |
| [`WeakDifferentiability`](FatSingularSets/WeakDifferentiability.lean) | [`TranslationBound`](FatSingularSets/TranslationBound.lean) |
| [`WeakFluxDerivative`](FatSingularSets/WeakFluxDerivative.lean) | [`LinearSystemDerivatives`](FatSingularSets/LinearSystemDerivatives.lean), [`WeakChainRule`](FatSingularSets/WeakChainRule.lean) |
| [`WeakPowerNecessity`](FatSingularSets/WeakPowerNecessity.lean) | [`CantorNecessity`](FatSingularSets/CantorNecessity.lean) |
