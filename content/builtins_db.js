/**
 * Built-in Lean 4 & Mathlib reference database.
 * Provides instantaneous, zero-latency docstrings and signatures for
 * core tactics, standard library types, and keywords.
 */

(function () {
  // The last parts of names that 20 or more types of Lean's core, Batteries and Mathlib have
  // (counted in a build of Mathlib of 2026-12-09, without generated names).
  const COMMON_FIELDS = new Set(`
    Arbitrary Context Hom Rel State X abs add addCommGroup addCommMonoid adj adjunction aemeasurable
    aestronglyMeasurable algHom_ext algebra all and anti antisymm append apply arsinh assoc associator baseChange
    basis biUnion bijective bind borelSpace bot canLift cancel_left cancel_right card cast category cexp clm_comp
    clog closure cocone codRestrict coe coe_add coe_bot coe_comap coe_comp coe_copy coe_div coe_iInf coe_id
    coe_inf coe_inj coe_injective coe_inv coe_map coe_mk coe_mk' coe_mul coe_natCast coe_neg coe_of coe_ofClass
    coe_one coe_pow coe_prod coe_sInf coe_smul coe_sub coe_subtype coe_sup coe_top coe_trans coe_zero
    colimitCocone comap comap_comap comap_comp comap_id comap_top comm commMonoid commRing comp comp_assoc comp_id
    comp_left comp_right compactSpace compl comp₂ condition congr congr' congr_fun congr_of_eventuallyEq
    congr_right conj cons const const_mul const_smul contDiff continuous continuousAt continuousOn continuousSMul
    continuousWithinAt copy copy_eq cos countable cpow curry decidable deriv desc diff differentiableAt
    differentiableOn dist dist_eq distribMulAction div div_const domRestrict drop dual empty encodable eq equiv
    equivalence erase eta eval exists exp ext ext' extend fac filter finite finsetProd fintype flip forall forget
    forget_map free fst fullyFaithful funLike functor gc_map_comap get gi hasFDerivAt hasLimit hasLimitsOfShape
    head hom homEquiv homMk hom_comp hom_ext hom_id hom_ofHom iInf iInter iSup iUnion id id_comp iff im image imp
    inclusion ind induced induction induction_on inf infinite inhabited injective inl inner inr insert integrable
    inter inv inverse inv₀ isCentralScalar isClosed isColimit isCompact isEmpty isScalarTower iso isoMk iterate
    ker le left leftUnitor length lift lift' lift_comp_of lift_mk lift_of lift_unique limitCone linearEquiv
    linearOrder log lt map map' mapEquiv mapIso map_add map_bot map_comp map_comp_map map_eq map_iSup map_id
    map_inf map_injective map_le_iff_le_comap map_map map_mk map_mono map_mul map_neg map_one map_smul map_sub
    map_sup map_surjective map_top map_zero map₂ matrix measurable mem mem_bot mem_carrier mem_comap mem_iInf
    mem_inf mem_map mem_mk mem_prod mem_range mem_sInf mem_top merge min mk' mk_le_mk mk_one mk_surjective mk_zero
    module mono mono_left monoid monotone mul mul' mulAction mulRight mul_const mul_left mul_right ne_zero neg nil
    nonempty nonneg nontrivial norm obj of of_comp of_eq of_equiv of_finite of_injective of_inv of_isEmpty of_iso
    of_le of_map of_subsingleton of_surjective one op opEquiv orderBot out over partialOrder pi piMap piecewise
    pos postcomp pow precomp preimage prod prodEquiv prodMap prodMk prod_mono proj pullback quotient range re refl
    refl_symm refl_trans reindex repr respectsIso restrict restrictScalars reverse rfl right rightUnitor ring rpow
    run sInter sUnion self self_trans_symm setoid shrinkable sigma sin single singleton size smul smulCommClass
    smul_const snd sqrt star sub subset subsingleton subtype subtypeVal subtype_injective succ sum sup surjective
    swap symm symm_apply_eq symm_bijective symm_symm symm_trans_self tail take toFun top trans trans_refl
    transpose triangle trivial ulift uncurry uniformContinuous union unique univ unop update w wellFoundedLT
    whiskerLeft whiskerRight zero zero_mem zpow
  `.trim().split(/\s+/));

  // What 10 or more names of the library start with (`Finset.…`), counted there too.
  const LIBRARY_NAMESPACES = new Set(`
    ADEInequality AEMeasurable AList Abelianization AbsoluteValue AbsolutelyContinuousOnInterval Absorbent Absorbs
    AbstractCompletion AbstractMeasure AbstractSimplicialComplex Acc AccPt Action AddAction AddActionHom AddAut
    AddChar AddCircle AddCommGroup AddCommGrpCat AddCommMonCat AddCommMonoid AddCommute AddCon AddConjClasses
    AddConstEquiv AddConstMap AddConstMapClass AddEquiv AddEquivClass AddGroup AddGroupExtension AddGroupFilterBasis
    AddGroupNorm AddGroupSeminorm AddGroupSeminormClass AddGroupTopology AddGrpCat AddHom AddLECancellable
    AddLocalization AddMagma AddMagmaCat AddMemClass AddMonCat AddMonoid AddMonoidAlgebra AddMonoidHom
    AddMonoidHomClass AddOpposite AddOreLocalization AddQuantale AddRightCancelMonoid AddSemiconjBy AddSemigroup
    AddSemigroupIdeal AddSemigrp AddSubgroup AddSubgroupClass AddSubmonoid AddSubmonoidClass AddSubsemigroup
    AddTorsor AddUnits AddValuation Additive AdicCompletion AdjoinRoot Aesop Affine AffineBasis AffineEquiv
    AffineIndepOn AffineIndependent AffineIsometry AffineIsometryEquiv AffineMap AffineSpace AffineSubspace
    AkraBazziRecurrence AlexDisc Alexandrov AlgCat AlgEquiv AlgHom AlgHomClass Algebra AlgebraNorm Algebraic
    AlgebraicClosure AlgebraicGeometry AlgebraicIndependent AlgebraicTopology AlternatingMap AnalyticAt AnalyticOn
    AnalyticOnNhd AnalyticWithinAt And AntilipschitzWith AntisymmRel Antitone AntitoneOn Antivary AntivaryOn
    ApplicativeTransformation ApproximatesLinearOn Archimedean ArchimedeanClass ArchimedeanOrder ArithmeticFunction
    Array Associated Associates Asymptotics AugmentedSimplexCategory BEq BaireMeasurableSet Balanced Basis Batteries
    BddAbove BddBelow BddDistLat BddLat BddOrd Behrend Besicovitch BesselPotentialSpace BialgCat BialgEquiv BialgHom
    Bialgebra Bicategory Bifunctor BigOperators BiheytingHom Bimod BinaryTree Bipointed BirdDet BitVec Bitraversable
    Bool BoolAlg BoolRing BooleanAlgebra BooleanRing BooleanSubalgebra Booleanisation Bornology BotHom
    BoundedContinuousFunction BoundedLatticeHom BoundedOrderHom BoundedVariationOn BoundingSieve BoxIntegral
    BumpCovering Bundle ByteArray ByteSlice CFC CFilter CPolynomialAt CPolynomialOn CStarAlgebra CStarMatrix
    CStarModule CStarRing Cache CanonicallyOrderedAdd CantorBendixson CantorScheme Cardinal CartanMatrix
    CategoryTheory CauSeq Cauchy CauchyFilter CauchySeq CentroidHom ChainCompletePartialOrder ChainComplex Char
    CharP CharTwo CharZero CharacterModule ChartedSpace ChartedSpaceCore Chebyshev ChevalleyThm Choose Circle
    CircleDeg1Lift CircleIntegrable Class ClassGroup Classical Cli CliffordAlgebra CliffordAlgebraComplex
    CliffordAlgebraQuaternion ClopenUpperSet ClosedAddSubgroup ClosedSubgroup ClosedSubmodule ClosureOperator
    ClusterPt CoalgCat CoalgEquiv CoalgHom Coalgebra CoassocSimps CochainComplex CocompactMap Codisjoint Coheyting
    CoheytingHom Colex Collinear Combinatorics CommAlgCat CommBialgCat CommCStarAlgebra CommGroup CommGrpCat
    CommHopfAlgCat CommMonCat CommMonoid CommRing CommRingCat CommSemiRingCat CommSemiring Commute CompHaus
    CompHausLike CompactCoherentification CompactConvergenceCLM CompactExhaustion CompactlyGenerated
    CompactlySupportedContinuousMap Compactum Complementeds CompleteLat CompleteLattice CompleteLatticeHom
    CompleteLinearOrder CompleteOrthogonalIdempotents CompleteSublattice Complex ComplexShape Composition
    CompositionAsSet CompositionSeries Computability Computable ComputablePred Computation Con ConcaveOn Concept
    Condensed CondensedMod CondensedSet ConditionallyCompleteLinearOrder ConditionallyCompleteLinearOrderedField
    Configuration CongruenceSubgroup Congruent ConjAct ConjClasses ConjRootClass ConnectedComponents ContAction
    ContDiff ContDiffAt ContDiffBump ContDiffMapSupportedIn ContDiffOn ContDiffPointwiseHolderAt ContDiffWithinAt
    ContIntertwiningMap ContMDiff ContMDiffAt ContMDiffMap ContMDiffOn ContMDiffSection ContMDiffWithinAt
    ContRepresentation ContT ContextFreeGrammar ContextFreeRule Continuous ContinuousAddEquiv ContinuousAddMonoidHom
    ContinuousAffineEquiv ContinuousAffineMap ContinuousAlgEquiv ContinuousAlgHom ContinuousAlternatingMap
    ContinuousAt ContinuousCohomology ContinuousGeneratedByCat ContinuousLinearEquiv ContinuousLinearMap
    ContinuousLinearMapWOT ContinuousMap ContinuousMapZero ContinuousMonoidHom ContinuousMulEquiv
    ContinuousMultilinearMap ContinuousOn ContinuousOpenMap ContinuousOrderHom ContinuousSMul ContinuousWithinAt
    ContractingWith Convex ConvexBody ConvexCone ConvexOn Convexity CountableInfClosed CountableSupClosed CovBy
    CovariantDerivative CoxeterMatrix CoxeterSystem CpltSepUniformSpace Ctop Cubic CurveIntegrable CuspForm
    CuspFormClass Cycle CyclotomicRing DFA DFinsupp DFunLike DMatrix Decidable DedekindCut Delone Dense DenseRange
    Denumerable Derivation Derivative DerivedCategory Descriptive DiffContOnCl DiffeologicalSpace Diffeology
    Diffeomorph Differentiable DifferentiableAt DifferentiableOn DifferentiableWithinAt Differential Digraph
    DihedralGroup Dilation DilationEquiv Dioph DirSupClosed DirSupClosedOn DirSupInacc DirSupInaccOn DirectLimit
    DirectSum Directed DirectedOn DirichletCharacter DiscrTreeExt DiscreteConvolution DiscreteMeasurableSpace
    DiscreteQuotient DiscreteTiling DiscreteTopology DiscreteUniformity Disjoint DistLat DistribMulAction
    DistribMulActionHom Distribution Distributions DividedPowerAlgebra DividedPowers DivisibleHull DivisionRing
    DomAddAct DomMulAct DoubleCentralizer DoubleCoset DoubleQuot DualNumber Dvd Dyadic DyckWord Dynamics EIO EMetric
    EMetricSpace ENNReal ENat EReal EStateM EckmannHilton EisensteinSeries Encodable Eq Equicontinuous
    EquicontinuousOn Equidecomp Equiv EquivFunctor EquivLike Equivalence Erased Ergodic EsakiaHom Euclidean
    EuclideanDomain EuclideanGeometry EuclideanSpace EulerProduct EulerSine Even Except ExceptCpsT ExceptT Exists
    ExistsAndEq ExistsContDiffBumpBase ExistsUnique ExpChar ExpGrowth ExteriorAlgebra FDRep FDerivMeasurableAux
    FGModuleCat FGModuleRepr FP FaithfulSMul Fermat42 FiberBundle FiberBundleCore FiberPrebundle Field Filter
    FilterBasis Fin Fin2 FinBddDistLat FinBoolAlg FinEnum FinPartOrd FinTopCat FinVec Finite FiniteAddGrp
    FiniteArchimedeanClass FiniteDimensional FiniteField FiniteGaloisIntermediateField FiniteGrp
    FiniteIndexNormalAddSubgroup FiniteIndexNormalSubgroup FiniteInter FiniteMulArchimedeanClass FiniteMultiplicity
    Finmap Finpartition Finset Finsupp Fintype FintypeCat FirstOrder FixedDetMatrices FixedPoints Flag Float Float32
    FloatArray FloorRing FloorSemiring Flow ForInStep FormalGroup FormalMultilinearSeries FourierTransform
    FractionRing FractionalIdeal FrameHom FreeAbelianGroup FreeAddCommGroup FreeAddGroup FreeAddGroupBasis
    FreeAddMagma FreeAddMonoid FreeAddSemigroup FreeAlgebra FreeCommGroup FreeCommRing FreeGroup FreeGroupBasis
    FreeLieAlgebra FreeMagma FreeMonoid FreeRing FreeSemigroup FreeSimplexQuiver Frm FunLike FunOnFinite Function
    FunctionField Functor FundamentalGroup FundamentalGroupoid FundamentalGroupoidFunctor GCDMonoid
    GaloisCoinsertion GaloisConnection GaloisInsertion GaussianFourier GaussianInt GenContFract GenLoop
    GeneralSchauderBasis GeneratedByTopCat Geometry GradedAlgHom GradedAlgebra GradedMonoid GradedRing GradedRingHom
    GradedTensorProduct Graph GromovHausdorff Group GroupExtension GroupFilterBasis GroupLike GroupNorm
    GroupSeminorm GroupTopology GroupWithZero GrpCat GrpWithZero HEq HNNExtension HVertexOperator HahnEmbedding
    HahnModule HahnSeries Hamming HasCardinalLT HasCompactMulSupport HasCompactSupport HasDerivAt HasDerivAtFilter
    HasDerivWithinAt HasFDerivAt HasFDerivAtFilter HasFDerivWithinAt HasFPowerSeriesAt HasFPowerSeriesOnBall
    HasFPowerSeriesWithinAt HasFPowerSeriesWithinOnBall HasFTaylorSeriesUpTo HasFTaylorSeriesUpToOn HasFibers
    HasFiniteFPowerSeriesAt HasFiniteFPowerSeriesOnBall HasGradientAt HasLineDerivAt HasLineDerivWithinAt
    HasMFDerivAt HasMFDerivWithinAt HasProd HasStrictDerivAt HasStrictFDerivAt HasSum HasSumUniformlyOn Height
    HeytAlg Heyting HeytingHom HilbertBasis Hindman HolderOnWith HolderWith Holor Homeomorph HomogeneousIdeal
    HomogeneousLocalization HomogeneousSubsemiring Homogenization HomologicalComplex HomologicalComplexUpToQuasiIso
    HomologicalComplex₂ HomotopicalAlgebra Homotopy HomotopyCategory HomotopyEquiv HomotopyGroup HopfAlgCat
    HopfAlgebra HurwitzKernelBounds HurwitzZeta Hypergraph HypergraphLike Hyperreal IO ISize Id Ideal IdealFilter
    Iff ImplicitFunctionData ImportGraph IncidenceAlgebra IncidenceSystem Inclusion IncompRel IndepMatroid
    IndexedPartition IndiscreteTopology InfClosed InfHom InfTopHom Infinite InfiniteGalois InformationTheory
    InitialSeg InnerProductGeometry InnerProductSpace Inseparable Int Int16 Int32 Int64 Int8 IntermediateField
    Interval IntervalIntegrable InvImage InverseSystem Invertible Irrational Irreducible IsAbsoluteValue IsAddCyclic
    IsAddFoelner IsAddFreimanHom IsAddFreimanIso IsAddKleinFour IsAddLeftRegular IsAddPGroup
    IsAddQuotientCoveringMap IsAddRegular IsAddRightRegular IsAddTorsion IsAddTorsionFree IsAddUnit IsAdicComplete
    IsAdjoinRoot IsAdjoinRootMonic IsAlgClosed IsAlgClosure IsAlgebraic IsAntichain IsApproximateAddSubgroup
    IsApproximateSubgroup IsArtinian IsArtinianRing IsAtom IsBaseChange IsBezout IsBot IsBoundedBilinearMap
    IsBoundedLinearMap IsBoundedSMul IsCHSHTuple IsCadlag IsCaglad IsCauSeq IsChain IsClopen IsClosed IsClosedMap
    IsClub IsCoatom IsCofinal IsCofinalFor IsCompact IsCompactElement IsCompactOpenCovered IsCompactOperator
    IsCompactSystem IsCompactlyGenerated IsCompl IsConj IsConjRoot IsConnected IsCoprime IsCountablyCompact
    IsCovariantDerivativeOn IsCoveringMap IsCoveringMapOn IsCyclic IsCyclotomicExtension IsDecompositionField
    IsDedekindDomain IsDenseEmbedding IsDenseInducing IsDiffImmersionAt IsDiscrete IsDiscreteValuationRing
    IsEllipticNet IsEmpty IsEvenlyCovered IsExposed IsExtrFilter IsExtrOn IsExtreme IsField IsFoelner IsFormallyReal
    IsFractionRing IsFreeAddGroup IsFreeGroup IsFreeGroupoid IsGLB IsGalois IsGaloisGroup IsGenericPoint IsGreatest
    IsGroupLikeElem IsGδ IsHausdorff IsHeckeTriple IsHilbertSum IsHomeomorph IsIdempotentElem IsIntegral
    IsIntegralClosure IsIntegrallyClosed IsIrreducible IsKleinFour IsLUB IsLeast IsLeftContinuous IsLeftRegular
    IsLindelof IsLinearMap IsLinearSet IsLinearTopology IsLocalDiffeomorph IsLocalDiffeomorphAt IsLocalExtr
    IsLocalExtrOn IsLocalFrameOn IsLocalHomeomorph IsLocalHomeomorphOn IsLocalMax IsLocalMaxOn IsLocalMin
    IsLocalMinOn IsLocalRing IsLocalization IsLocalizedModule IsLocallyConstant IsLowerSet IsLprojection IsManifold
    IsMax IsMaxChain IsMaxFilter IsMaxOn IsMin IsMinFilter IsMinOn IsModularLattice IsModuleTopology
    IsMulCommutative IsMulFreimanHom IsMulFreimanIso IsMulTorsion IsMulTorsionFree IsNilpotent IsNoetherian
    IsNoetherianRing IsNonarchimedean IsNonarchimedeanLocalField IsOfFinAddOrder IsOfFinOrder IsOpen IsOpenMap
    IsOpenQuotientMap IsOrderBornology IsOrderedAddMonoid IsOrderedMonoid IsPGroup IsPRadical IsPathConnected
    IsPerfectClosure IsPiSystem IsPicardLindelof IsPreconnected IsPredArchimedean IsPreirreducible IsPrimePow
    IsPrimitiveRoot IsPrincipalIdealRing IsProperMap IsPurelyInseparable IsQuotientCoveringMap IsRealClosed
    IsRegular IsRelLowerSet IsRelPrime IsRelUpperSet IsRetrocompact IsRightContinuous IsRightContinuousOn
    IsRightRegular IsSMulRegular IsScalarTower IsSelfAdjoint IsSelfInv IsSelfNeg IsSemilinearSet IsSemisimpleModule
    IsSemisimpleRing IsSepClosed IsSeparable IsSimpleAddGroup IsSimpleGroup IsSimpleModule IsSimpleOrder
    IsSimpleRing IsSl2Triple IsSquare IsStarNormal IsStarOrtho IsStarPartialIsometry IsStarProjection
    IsStrictOrderedRing IsStrictlyPositive IsStrongAntichain IsSublattice IsSumSq IsSymmetricAlgebra IsTensorProduct
    IsTop IsTopologicalAddGroup IsTopologicalGroup IsTopologicallyNilpotent IsTranscendenceBasis IsUltraUniformity
    IsUltrametricDist IsUnifLocDoublingMeasure IsUniformAddGroup IsUniformEmbedding IsUniformGroup IsUniformInducing
    IsUnit IsUnital IsUpperSet IsValuativeTopology IsZGroup IsometricContinuousFunctionalCalculus Isometry
    IsometryClass IsometryEquiv Joined JoinedIn JordanHolderLattice KaehlerDifferential LDL LE LSeries
    LSeriesSummable LT LTSeries Lagrange Lake Language Lat Lattice LatticeHom LaurentPolynomial LaurentSeries
    LawfulBitraversable LawfulMonadStateOf Lean LeanExport LeanSearchClient Left LeftInvariantDerivation
    LeftOrdContinuous Lex LieAlgebra LieDerivation LieEquiv LieHom LieIdeal LieModule LieModuleEquiv LieModuleHom
    LieRinehartAlgebra LieRinehartSubalgebra LieRing LieSubalgebra LieSubmodule LightCondMod LightCondSet
    LightCondensed LightProfinite LinOrd LineDeriv LinearAlgebra LinearEquiv LinearGrowth LinearIndepOn
    LinearIndependent LinearIsometry LinearIsometryEquiv LinearLocallyFiniteOrder LinearMap LinearOrder
    LinearOrderedAddCommGroup LinearOrderedAddCommGroupWithTop LinearOrderedCommGroup LinearOrderedCommGroupWithZero
    LinearOrderedField LinearPMap LinearRecurrence LiouvilleNumber LiouvilleWith LipschitzOnWith LipschitzWith List
    ListSlice Lists Lists' LocalSubring Locale Localization LocalizedModule LocallyBoundedMap
    LocallyBoundedVariationOn LocallyConstant LocallyConvexSpace LocallyFinite LocallyFiniteOrder LocallyLipschitz
    LocallyLipschitzOn LowerAdjoint LowerHemicontinuous LowerScottContinuous LowerSemicontinuous
    LowerSemicontinuousAt LowerSemicontinuousOn LowerSemicontinuousWithinAt LowerSet LucasLehmer MDifferentiable
    MDifferentiableAt MDifferentiableOn MDifferentiableWithinAt MLList Magma MagmaCat Manifold ManyOneDegree
    MapClusterPt Mathlib Matrix MatrixEquivTensor Matroid MaxTropical Maximal MaximalFor MaximalSpectrum MeasCat
    Measurable MeasurableEmbedding MeasurableEquiv MeasurableSet MeasurableSpace Measure MeasureTheory MemHolder
    Memℓp Meromorphic MeromorphicAt MeromorphicNFAt MeromorphicOn Metric MetricSpace MinTropical Minimal MinimalFor
    ModN ModP ModelWithCorners ModularForm ModularFormClass ModularGroup Module ModuleCat ModuleCon
    ModuleFilterBasis MonCat MonadSatisfying Monoid MonoidAlgebra MonoidHom MonoidHomClass MonoidWithZeroHom
    MonomialOrder Monotone MonotoneOn Monovary MonovaryOn MulAction MulActionHom MulAlgebraNorm MulArchimedeanClass
    MulArchimedeanOrder MulAut MulChar MulDistribMulAction MulDistribMulActionHom MulEquiv MulEquivClass MulHom
    MulLECancellable MulMemClass MulOpposite MulRingNorm MulRingSeminorm MulSemiringAction MulSemiringActionHom
    MultilinearMap Multipliable Multiplicative Multiset MvFunctor MvPFunctor MvPolynomial MvPowerSeries MvQPF NFA
    NNRat NNReal NONote Nat Ne NeZero NonAssocRing NonAssocSemiring NonUnitalAlgHom NonUnitalAlgebra
    NonUnitalIsometricContinuousFunctionalCalculus NonUnitalNonAssocSemiring NonUnitalRingHom NonUnitalStarAlgHom
    NonUnitalStarAlgebra NonUnitalStarRingHom NonUnitalStarSubalgebra NonUnitalStarSubsemiring NonUnitalSubalgebra
    NonUnitalSubring NonUnitalSubringClass NonUnitalSubsemiring NonUnitalSubsemiringClass NonarchAddGroupNorm
    NonarchAddGroupSeminorm NonarchimedeanAddGroup NonarchimedeanGroup Nondet Nonempty NonemptyFinLinOrd
    NonemptyInterval Nonneg NontrivialTopology Normal NormedAddCommGroup NormedAddGroup NormedAddGroupHom
    NormedAlgebra NormedCommGroup NormedDivisionRing NormedField NormedGroup NormedRing NormedSpace Nucleus Num
    NumberField NzsNum ODE ONote Odd OmegaCompletePartialOrder OneHom OnePoint OpenAddSubgroup OpenNormalAddSubgroup
    OpenNormalSubgroup OpenPartialHomeomorph OpenSubgroup Opens Opposite Option OptionT Or Ord Order
    OrderAddMonoidHom OrderAddMonoidIso OrderBot OrderDual OrderEmbedding OrderHom OrderHomClass OrderIso
    OrderIsoClass OrderMonoidHom OrderMonoidIso OrderMonoidWithZeroHom OrderRingHom OrderRingIso OrderTop OrderType
    OrderedFinpartition Ordering Ordinal OrdinalApprox Ordnode Ordset OreLocalization Orientation OrthogonalFamily
    OrthogonalIdempotents Orthonormal OrthonormalBasis PEquiv PFun PFunctor PLift PMF PNat PProd PSet PSigma PSum
    PUnit Padic PadicAlgCl PadicComplex PadicInt PadicSeq PairReduction Pairwise Part PartOrd PartOrdEmb
    PartialDiffeomorph PartialEquiv PartialHomeomorph PartialOrder Partition PartitionOfUnity Partrec Path Pell
    PerfectClosure PerfectRing Perfection PerfectionMap PeriodPair PhragmenLindelof Pi PiCountable PiLp PiNat
    PiTensorProduct Plausible Pointed PointedCone PointwiseConvergenceCLM PolishSpace Poly PolyEquivTensor Polygon
    Polynomial PolynomialLaw PolynomialModule PolynormableSpace PontryaginDual PosNum Positive
    PositiveContinuousLinearMap PositiveLinearMap PowerBasis PowerSeries PreAbstractSimplicialComplex PreErgodic
    PreQuasiregular PreTilt PredOrder Prefunctor Preord Preorder PresentedAddGroup PresentedAddMonoid PresentedGroup
    PresentedMonoid PresheafOfModules PresheafOfModulesOfCommRing PrespectralSpace Primcodable Prime PrimeMultiset
    PrimeSpectrum PrimitiveSpectrum Primrec PrimrecPred PrimrecRel Primrec₂ PrincipalSeg ProbabilityTheory Prod
    Profinite ProfiniteAddGrp ProfiniteGrp ProjectiveSpectrum Projectivization ProofWidgets Prop ProperCone
    PseudoEMetricSpace PseudoEpimorphism PseudoMetric PseudoMetricSpace PythagoreanTriple QPF Qq QuadraticAlgebra
    QuadraticForm QuadraticMap QuadraticModuleCat Quandle Quantale QuasiErgodic QuasispectrumRestricts Quaternion
    QuaternionAlgebra QuaternionGroup Quiver Quot QuotSMulTop Quotient QuotientAddGroup QuotientGroup RBTree RCLike
    RKHS Rack Random Rat RatFunc RayVector ReaderT Real RealRMK RecursiveIn RegularExpression RegularWreathProduct
    Rel RelEmbedding RelHom RelHomClass RelIso RelSeries Relation Relator Rep Representation RestrictScalars
    RestrictedProduct Right RightCancelMonoid RightDerivMeasurableAux RightOrdContinuous Ring RingAut RingCat
    RingCon RingCone RingEquiv RingFilterBasis RingHom RingHomInvPair RingInvo RingNorm RingOfIntegers
    RingPreordering RingQuot RingSeminorm RingSubgroupsBasis RingTheory RingTopology RootPairing RootedTree SFinKer
    SModEq SMul SMulCommClass SMulCon SNum SSet SSetPair ST SameRay Sat SatisfiesM SaturatedAddSubmonoid
    SaturatedSubmonoid Sbtw SchauderBasis SchwartzMap ScottContinuous ScottContinuousOn SemiNormedGrp SemiNormedGrp₁
    SemiRingCat SemiSimplexCategory SemiconjBy SemidirectProduct Semifield Semigroup SemigroupIdeal Semigrp
    SemilatInfCat SemilatSupCat SemilatticeInf SemilatticeSup SemilinearIsometryClass SemilinearMapClass
    SemimoduleCat Seminorm SeminormFamily SeminormedAddCommGroup SeminormedAddGroup SeminormedCommGroup
    SeminormedGroup Semiquot Semiring SemistandardYoungTableau SeparatedNhds SeparatingDual SeparationQuotient
    Sequential SequentiallyComplete Set SetLike SetRel SetSemiring Setoid ShareCommon SheafOfModules Shrink
    ShrinkingLemma Sigma SignType Similar SimpleGraph SimplexCategory SimplexCategoryGenRel SimplicialObject Simps
    SingularManifold SkewMonoidAlgebra SkewPolynomial SlashInvariantForm SmoothBumpCovering SmoothBumpFunction
    SmoothPartitionOfUnity SnakeLemma SpecialLinearGroup Specialization Specializes SpectralMap SpectrumRestricts
    Squarefree StalkSkyscraperPresheafAdjunctionAuxs StandardEtalePair StandardEtalePresentation StandardSubspace
    StarAlgEquiv StarAlgHom StarAlgebra StarConvex StarMonoidHom StarMulEquiv StarOrderedRing StarRingEquiv
    StarSubalgebra StarSubsemiring StateCpsT StateRefT' StateT StateTransition Std StieltjesFunction Stirling
    Stonean Stream' StrictAnti StrictAntiOn StrictConcaveOn StrictConvex StrictConvexOn StrictMono StrictMonoOn
    String StrongDual StructureGroupoid SubAddAction SubMulAction Subalgebra Subarray Subbimodule Subfield
    SubfieldClass Subgroup SubgroupClass Sublattice Sublocale Submodule Submonoid SubmonoidClass Subrel
    Subrepresentation Subring SubringClass Subsemigroup Subsemiring SubsemiringClass Subsingleton Subspace Substring
    Subtype SuccOrder Sum Summable SummationFilter SupBotHom SupClosed SupHom Sylow Sym Sym2 SymAlg SymbolicDynamics
    SymmetricAlgebra SymmetricMap SymmetricPower SymplecticGroup System SzemerediRegularity T2Quotient Tactic
    TangentBundle TannakaDuality Task TateCohomology TemperedDistribution TendstoLocallyUniformly
    TendstoLocallyUniformlyOn TendstoUniformly TendstoUniformlyOn TendstoUniformlyOnFilter TensorAlgebra TensorPower
    TensorProduct TensorialAt TestFunction ThreeAPFree ThreeGPFree Thunk TopCat TopCommRingCat TopHom TopModuleCat
    TopPair TopRep TopologicalAddGroup TopologicalGroup TopologicalSpace Topology TotalAddMonoidAlgebra
    TotalMonoidAlgebra TotallyBounded Transcendental Traversable Tree TrivSqZeroExt Trunc TruncatedWittVector Tuple
    Turing TwoP TwoPointing TwoSidedIdeal TypeCat TypeVec UInt16 UInt32 UInt64 UInt8 ULift ULiftable ULower USize UV
    Ultrafilter UnconditionalSchauderBasis Uniform UniformCauchySeqOn UniformContinuous UniformContinuousOn
    UniformConvergenceCLM UniformEquiv UniformFun UniformOnFun UniformSpace UniformSpaceCat Unique UniqueAdd
    UniqueDiffOn UniqueDiffWithinAt UniqueFactorizationMonoid UniqueMDiffOn UniqueMDiffWithinAt UniqueMul
    UnitAddTorus Unitary Unitization Units UniversalEnvelopingAlgebra UpperHalfPlane UpperHemicontinuous
    UpperHemicontinuousAt UpperHemicontinuousOn UpperHemicontinuousWithinAt UpperScottContinuous
    UpperScottContinuousOn UpperSemicontinuous UpperSemicontinuousAt UpperSemicontinuousOn
    UpperSemicontinuousWithinAt UpperSet Urysohns VAddAssocClass Valuation ValuationRing ValuationSubring
    ValuativeExtension ValuativeRel ValueDistribution Valued Vector Vector3 VectorBundle VectorBundleCore
    VectorField VectorFourier VectorPrebundle VertexOperator VitaliFamily VonNeumannAlgebra WCovBy WType Wbtw
    WeakBilin WeakDual WeakFEPair WeakSpace WeierstrassCurve WellFounded WellFoundedGT WellFoundedLT WfDvdMonoid
    WithAbs WithBot WithBotTop WithCStarModule WithConv WithIdeal WithLp WithOne WithSeminorms WithTop WithTopology
    WithVal WithZero WithZeroTopology WittVector WriterT YoungDiagram ZFClass ZFSet ZLattice ZMod ZModModule ZNum
    ZSpan ZeroAtInftyContinuousMap ZeroHom ZerothHomotopy ZetaAsymptotics Zsqrtd
  `.trim().split(/\s+/));

  const LEAN_BUILTINS = {
    // === TACTICS ===
    "simp": {
      name: "simp",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Simp",
      typeSignature: "simp [lemma1, lemma2, ← lemma3] (at h)?",
      docstring: `The **simplifier** rewrites subexpressions using conditional equational theorems and reduction rules tagged with the \`@[simp]\` attribute.

**Usage:**
- \`simp\`: Simplify current goal.
- \`simp [h1, h2]\`: Simplify using additional lemmas \`h1\`, \`h2\`.
- \`simp [← h]\`: Rewrite in reverse direction using \`h\`.
- \`simp [-h]\`: Temporarily disable simplification rule \`h\`.
- \`simp only [h1, h2]\`: Use *only* the specified lemmas, ignoring global simp set.
- \`simp at h\`: Simplify hypothesis \`h\` instead of the target goal.
- \`simp at *\`: Simplify all hypotheses and the goal.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Simp.html",
      source: "builtin"
    },
    "rw": {
      name: "rw",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Rewrite",
      typeSignature: "rw [h1, ← h2] (at loc)?",
      docstring: `**Rewrite** target or hypotheses using equalities, equivalences, or bi-implications.

**Usage:**
- \`rw [h]\`: Rewrites the first matching subterm in the goal with the right-hand side of \`h\`.
- \`rw [← h]\`: Rewrites using \`h\` from right to left.
- \`rw [h1, h2]\`: Sequences multiple rewrites.
- \`rw [h] at h2\`: Rewrites inside hypothesis \`h2\`.
- Automatically calls \`try rfl\` after rewriting.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Rewrite.html",
      source: "builtin"
    },
    "rewrite": {
      name: "rewrite",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Rewrite",
      typeSignature: "rewrite [h1, ← h2] (at loc)?",
      docstring: `Identical to \`rw\`, but does not attempt to close the goal with \`rfl\` automatically.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Rewrite.html",
      source: "builtin"
    },
    "apply": {
      name: "apply",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Basic",
      typeSignature: "apply e",
      docstring: `Unifies the target goal with the conclusion of the expression \`e\`, creating new subgoals for each argument of \`e\` that was not solved by unification.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Basic.html",
      source: "builtin"
    },
    "exact": {
      name: "exact",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Basic",
      typeSignature: "exact e",
      docstring: `Closes the current goal by providing an exact proof term \`e\` whose type is definitionally equal to the goal type.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Basic.html",
      source: "builtin"
    },
    "intro": {
      name: "intro",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Basic",
      typeSignature: "intro x y ...",
      docstring: `Introduces universally quantified variables (\`∀\`) or hypothesis premises (\`→\`) from the goal into the local context.

**Usage:**
- \`intro x\`: introduces one variable or hypothesis with name \`x\`.
- \`intro x y z\`: introduces three successive binders.
- \`intro (x : α)\`: introduces with explicit type checking.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Basic.html",
      source: "builtin"
    },
    "intros": {
      name: "intros",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Basic",
      typeSignature: "intros x y ...",
      docstring: `Repeatedly introduces binders into the local context. Without arguments, introduces as many as possible with generated names.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Basic.html",
      source: "builtin"
    },
    "rfl": {
      name: "rfl",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Basic",
      typeSignature: "rfl",
      docstring: `Closes a goal of the form \`a = b\`, \`HEq a b\`, or any relation registered with \`@[refl]\`, if \`a\` and \`b\` are definitionally equal.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Basic.html",
      source: "builtin"
    },
    "cases": {
      name: "cases",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Basic",
      typeSignature: "cases e (with | c1 x => ... | c2 y => ...)?",
      docstring: `Performs case analysis on an inductive type or hypothesis \`e\`. Generates one subgoal for each constructor of \`e\`'s type.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Basic.html",
      source: "builtin"
    },
    "rcases": {
      name: "rcases",
      kind: "tactic",
      module: "Mathlib.Tactic.RCases",
      typeSignature: "rcases e with ⟨x, y, z⟩ | ⟨a, b⟩",
      docstring: `**Recursive case analysis** / destructuring on terms and hypotheses according to a pattern.

**Usage:**
- \`rcases h with ⟨x, y⟩\`: Destructures a conjunction or existential \`h\`.
- \`rcases h with h1 | h2\`: Case splits on a disjunction (\`Or\`).`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/RCases.html",
      source: "builtin"
    },
    "obtain": {
      name: "obtain",
      kind: "tactic",
      module: "Mathlib.Tactic.RCases",
      typeSignature: "obtain ⟨x, hx⟩ : ∃ x, P x := proof",
      docstring: `Binds an existential witness and hypothesis from a proof term or current goal, combining \`have\` with \`rcases\` pattern destructuring.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/RCases.html",
      source: "builtin"
    },
    "induction": {
      name: "induction",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Induction",
      typeSignature: "induction n (with | zero => ... | succ n ih => ...)?",
      docstring: `Performs mathematical or structural induction on a term \`n\` of an inductive type (such as \`Nat\`, \`List\`, etc.), providing induction hypotheses for recursive constructors.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Induction.html",
      source: "builtin"
    },
    "have": {
      name: "have",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Basic",
      typeSignature: "have h : P := proof",
      docstring: `Introduces a new intermediate lemma or hypothesis \`h : P\` into the local context. Subgoals are created if proof is omitted.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Basic.html",
      source: "builtin"
    },
    "let": {
      name: "let",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Basic",
      typeSignature: "let x : T := val",
      docstring: `Introduces a local definition \`x\` with value \`val\` into the context. Unlike \`have\`, \`let\` preserves the computational equality \`x = val\`.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Basic.html",
      source: "builtin"
    },
    "suffices": {
      name: "suffices",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Basic",
      typeSignature: "suffices h : P by ...",
      docstring: `Declares that proving \`P\` is sufficient to prove the current goal, replacing the current goal with \`P\` and creating a secondary goal to show \`P → CurrentGoal\`.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Basic.html",
      source: "builtin"
    },
    "ext": {
      name: "ext",
      kind: "tactic",
      module: "Mathlib.Tactic.Ext",
      typeSignature: "ext x y ...",
      docstring: `Applies **extensionality lemmas** to prove that two complex structures, functions, or sets are equal if their components or values on all points are equal (e.g. \`f = g ↔ ∀ x, f x = g x\`).`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Ext.html",
      source: "builtin"
    },
    "ring": {
      name: "ring",
      kind: "tactic",
      module: "Mathlib.Tactic.Ring",
      typeSignature: "ring",
      docstring: `Proves identities in commutative (semi)rings by putting expressions into a normal polynomial form. Works over \`ℕ\`, \`ℤ\`, \`ℚ\`, \`ℝ\`, \`ℂ\`, polynomial rings, etc.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Ring.html",
      source: "builtin"
    },
    "linarith": {
      name: "linarith",
      kind: "tactic",
      module: "Mathlib.Tactic.Linarith",
      typeSignature: "linarith (only [h1, h2])?",
      docstring: `**Linear arithmetic solver**: finds contradictions or proves equalities/inequalities among linear equations using Fourier-Motzkin elimination.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Linarith.html",
      source: "builtin"
    },
    "omega": {
      name: "omega",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Omega",
      typeSignature: "omega",
      docstring: `Decision procedure for **Presburger arithmetic** over integers (\`Int\`) and natural numbers (\`Nat\`). Solves linear integer constraints with quantifiers, addition, subtraction, and multiplication by constants.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Omega.html",
      source: "builtin"
    },
    "norm_num": {
      name: "norm_num",
      kind: "tactic",
      module: "Mathlib.Tactic.NormNum",
      typeSignature: "norm_num (at loc)?",
      docstring: `Normalizes numerical expressions and calculates explicit numerical values/inequalities (e.g., \`2 + 2 = 4\`, \`17 < 34\`, prime tests).`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/NormNum.html",
      source: "builtin"
    },
    "positivity": {
      name: "positivity",
      kind: "tactic",
      module: "Mathlib.Tactic.Positivity",
      typeSignature: "positivity",
      docstring: `Proves that an expression is positive (\`0 < x\`), non-negative (\`0 ≤ x\`), or non-zero (\`x ≠ 0\`) by analyzing the signs of its constituent operations.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Positivity.html",
      source: "builtin"
    },
    "gcongr": {
      name: "gcongr",
      kind: "tactic",
      module: "Mathlib.Tactic.GCongr",
      typeSignature: "gcongr",
      docstring: `**Generalized congruence**: simplifies goals involving relations (\`=\`, \`≤\`, \`<\`) by stripping common monotone functions and matching arguments pairwise.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/GCongr.html",
      source: "builtin"
    },
    "aesop": {
      name: "aesop",
      kind: "tactic",
      module: "Aesop",
      typeSignature: "aesop (add safe ...)?",
      docstring: `**Automated Extensible Search for Obvious Proofs**: white-box best-first proof search using rule sets of simplification, safe introductions, and backtracking branches.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Aesop.html",
      source: "builtin"
    },
    "tauto": {
      name: "tauto",
      kind: "tactic",
      module: "Mathlib.Tactic.Tauto",
      typeSignature: "tauto",
      docstring: `Closes goals that are propositional tautologies (intuitionistic or classical logic over \`∧\`, \`∨\`, \`¬\`, \`→\`, \`↔\`, \`True\`, \`False\`).`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Tauto.html",
      source: "builtin"
    },
    "assumption": {
      name: "assumption",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Basic",
      typeSignature: "assumption",
      docstring: `Looks for an hypothesis in the local context whose type unifies with the current goal, and applies it to close the goal.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Basic.html",
      source: "builtin"
    },
    "contradiction": {
      name: "contradiction",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Basic",
      typeSignature: "contradiction",
      docstring: `Closes the goal if the local context contains contradictory hypotheses (e.g. \`h : False\`, \`h1 : P\` and \`h2 : ¬P\`, or distinct constructors of an inductive type equal to each other).`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Basic.html",
      source: "builtin"
    },
    "constructor": {
      name: "constructor",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Basic",
      typeSignature: "constructor",
      docstring: `Applies the first applicable constructor of the inductive datatype of the goal (e.g., splits an \`And\` or \`Iff\` goal into two subgoals).`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Basic.html",
      source: "builtin"
    },
    "funext": {
      name: "funext",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Basic",
      typeSignature: "funext x y ...",
      docstring: `Applies functional extensionality to prove equality between functions: reduces \`f = g\` to \`∀ x, f x = g x\`.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Basic.html",
      source: "builtin"
    },
    "calc": {
      name: "calc",
      kind: "tactic",
      module: "Lean.Elab.Calc",
      typeSignature: "calc a = b := ... \\n   _ = c := ...",
      docstring: `Calculational proof mode for chaining transitive relations (like \`=\`, \`≤\`, \`<\`) step by step.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Calc.html",
      source: "builtin"
    },
    "dsimp": {
      name: "dsimp",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Simp",
      typeSignature: "dsimp (at loc)?",
      docstring: `**Definitional simplifier**: simplifies expressions only using definitional equalities, without altering the term structure or creating equality proof witnesses.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Simp.html",
      source: "builtin"
    },
    "unfold": {
      name: "unfold",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Basic",
      typeSignature: "unfold f (at loc)?",
      docstring: `Unfolds the definition of a specific function or constant \`f\` using its defining equations.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Basic.html",
      source: "builtin"
    },
    "split": {
      name: "split",
      kind: "tactic",
      module: "Lean.Elab.Tactic.Split",
      typeSignature: "split (at loc)?",
      docstring: `Splits target or hypothesis containing \`if ... then ... else\` or pattern match \`match ... with\` into separate branches.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Split.html",
      source: "builtin"
    },
    "sorry": {
      name: "sorry",
      kind: "tactic",
      module: "Init.Core",
      typeSignature: "sorry",
      docstring: `A placeholder / cheat tactic that closes any goal unconditionally with an axiom, producing a compiler warning. Used during development to sketch proofs.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Init/Core.html",
      source: "builtin"
    },

    // === CORE TYPES & CONSTANTS ===
    "Nat": {
      name: "Nat",
      kind: "inductive",
      module: "Init.Prelude",
      typeSignature: "inductive Nat : Type\\n| zero : Nat\\n| succ (n : Nat) : Nat",
      docstring: `The type of **natural numbers** (non-negative integers: \`0, 1, 2, ...\`), defined inductively as Peano numbers. Supports arbitrary-precision arithmetic at runtime.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Nat",
      source: "builtin"
    },
    "Int": {
      name: "Int",
      kind: "inductive",
      module: "Init.Data.Int.Basic",
      typeSignature: "inductive Int : Type\\n| ofNat (n : Nat) : Int\\n| negSucc (n : Nat) : Int",
      docstring: `The type of **integers** (\`..., -2, -1, 0, 1, 2, ...\`), represented by natural numbers and negative successor offsets.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Init/Data/Int/Basic.html#Int",
      source: "builtin"
    },
    "Real": {
      name: "Real",
      kind: "def",
      module: "Mathlib.Data.Real.Basic",
      typeSignature: "def Real : Type",
      docstring: `The type of **real numbers** \`ℝ\`, defined as the completion of Cauchy sequences of rational numbers (\`ℚ\`). Notation: \`ℝ\`.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Real/Basic.html#Real",
      source: "builtin"
    },
    "Complex": {
      name: "Complex",
      kind: "structure",
      module: "Mathlib.Data.Complex.Basic",
      typeSignature: "structure Complex : Type where\\n  re : ℝ\\n  im : ℝ",
      docstring: `The type of **complex numbers** \`ℂ\`, represented as a pair of real numbers (real and imaginary parts). Notation: \`ℂ\`.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Complex/Basic.html#Complex",
      source: "builtin"
    },
    "List": {
      name: "List",
      kind: "inductive",
      module: "Init.Prelude",
      typeSignature: "inductive List (α : Type u) : Type u\\n| nil : List α\\n| cons (head : α) (tail : List α) : List α",
      docstring: `Finite linked lists of elements of type \`α\`. Standard functional list structure with \`[]\` and \`x :: xs\` constructors.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#List",
      source: "builtin"
    },
    "Array": {
      name: "Array",
      kind: "structure",
      module: "Init.Prelude",
      typeSignature: "structure Array (α : Type u) : Type u",
      docstring: `Dynamically sized array backed by a contiguous memory buffer. Provides \(O(1)\) index lookups and linear destructive updates when unshared.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Array",
      source: "builtin"
    },
    "Option": {
      name: "Option",
      kind: "inductive",
      module: "Init.Prelude",
      typeSignature: "inductive Option (α : Type u) : Type u\\n| none : Option α\\n| some (val : α) : Option α",
      docstring: `Represents an optional value: either \`some a\` containing a value of type \`α\`, or \`none\` representing absence.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Option",
      source: "builtin"
    },
    "Finset": {
      name: "Finset",
      kind: "structure",
      module: "Mathlib.Data.Finset.Basic",
      typeSignature: "structure Finset (α : Type u) : Type u where\\n  val : Multiset α\\n  nodup : Multiset.Nodup val",
      docstring: `The type of **finite sets** with elements of type \`α\`, represented as a multiset without duplicates. Supports decisive membership (\`x ∈ s\`) and finite operations (sum, prod, card).`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Finset/Basic.html#Finset",
      source: "builtin"
    },
    "Set": {
      name: "Set",
      kind: "def",
      module: "Mathlib.Data.Set.Basic",
      typeSignature: "def Set (α : Type u) : Type u := α → Prop",
      docstring: `The type of sets of elements of type \`α\`, identified with characteristic predicates \`α → Prop\`.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Set/Basic.html#Set",
      source: "builtin"
    },
    "Continuous": {
      name: "Continuous",
      kind: "def",
      module: "Mathlib.Topology.Basic",
      typeSignature: "def Continuous [TopologicalSpace α] [TopologicalSpace β] (f : α → β) : Prop",
      docstring: `A function \`f : α → β\` between topological spaces is **continuous** if the preimage of every open set in \`β\` is open in \`α\`.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Basic.html#Continuous",
      source: "builtin"
    },
    "TopologicalSpace": {
      name: "TopologicalSpace",
      kind: "class",
      module: "Mathlib.Topology.Basic",
      typeSignature: "class TopologicalSpace (α : Type u) : Type u",
      docstring: `Typeclass defining a **topology** on a set \`α\`, specifying which subsets are considered open and satisfying the axioms of topology.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Basic.html#TopologicalSpace",
      source: "builtin"
    },
    "Finset.sum": {
      name: "Finset.sum",
      kind: "def",
      module: "Mathlib.Algebra.BigOperators.Group.Finset",
      typeSignature: "def Finset.sum [AddCommMonoid β] (s : Finset α) (f : α → β) : β",
      docstring: `Sum of a function \`f\` evaluated over all elements of a finite set \`s\`: \`∑ x ∈ s, f x\`.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Group/Finset.html#Finset.sum",
      source: "builtin"
    },
    "List.map": {
      name: "List.map",
      kind: "def",
      module: "Init.Data.List.Basic",
      typeSignature: "def List.map (f : α → β) : List α → List β",
      docstring: `Applies function \`f\` to each element in a list, returning the resulting list.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Init/Data/List/Basic.html#List.map",
      source: "builtin"
    },
    "Subtype": {
      name: "Subtype",
      kind: "structure",
      module: "Init.Prelude",
      typeSignature: "structure Subtype {α : Sort u} (p : α → Prop) : Sort (max 1 u) where\\n  val : α\\n  property : p val",
      docstring: `A subtype \`{x : α // p x}\` pairs an underlying value \`x\` with a mathematical proof that \`x\` satisfies predicate \`p\`.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Subtype",
      source: "builtin"
    },
    "Decidable": {
      name: "Decidable",
      kind: "class",
      module: "Init.Prelude",
      typeSignature: "class inductive Decidable (p : Prop) : Type\\n| isFalse (h : ¬p) : Decidable p\\n| isTrue (h : p) : Decidable p",
      docstring: `Evidence that a proposition \`p\` is algorithmically decidable as either definitely true or definitely false, enabling \`if p then ... else ...\`.`,
      sourceUrl: "https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Decidable",
      source: "builtin"
    },
    // === TERM SYNTAX AND COMMANDS ===
    "mod_cast": {
      name: "mod_cast",
      kind: "syntax",
      module: "Lean.Elab.Tactic.NormCast",
      typeSignature: "mod_cast e",
      docstring: "Term syntax: normalizes the casts (`↑`) in the expected type and in the type of `e`, as `norm_cast` does, and then uses `e` (like `exact_mod_cast e` in tactic mode)."
    },
    "guard_msgs": {
      name: "#guard_msgs",
      kind: "command",
      module: "Lean.Elab.GuardMsgs",
      typeSignature: "#guard_msgs (drop? info|warning|error|all)? in command",
      docstring: "Runs the command after `in` and checks that the messages it logs are exactly the ones written in the doc comment before `#guard_msgs` (`/-- info: … -/`); a mismatch is an error. Used for tests."
    }
  };
  Object.setPrototypeOf(LEAN_BUILTINS, null); // looked up by words from the source: no `constructor`, `toString`, … from Object

  window.VersoBuiltins = {
    get(token) {
      if (!token) return null;
      if (LEAN_BUILTINS[token]) return LEAN_BUILTINS[token];
      // Try suffix or case insensitive match if applicable
      const direct = LEAN_BUILTINS[token];
      if (direct) return direct;
      // Search by exact name
      for (const key of Object.keys(LEAN_BUILTINS)) {
        if (key.toLowerCase() === token.toLowerCase()) {
          return LEAN_BUILTINS[key];
        }
      }
      return null;
    },
    /** Whether `x.name` says little about what `x` is: twenty or more types of the library have it. */
    isCommonField(name) {
      return COMMON_FIELDS.has(name);
    },
    /** Whether a namespace is one of the library's, which projects add to: `Finset`, `MeasureTheory.Measure`. */
    isLibraryNamespace(name) {
      return LIBRARY_NAMESPACES.has(String(name).split('.')[0]);
    },
    has(token) {
      return Boolean(this.get(token));
    },
    getAll() {
      return LEAN_BUILTINS;
    }
  };
})();
