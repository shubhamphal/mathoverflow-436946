module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

@[expose] public section
set_option maxSynthPendingDepth 3

namespace Mathoverflow436946

def IsRingOfDefinitionWithIdeal (A : Type*) [CommRing A] [τ : TopologicalSpace A]
    (A₀ : Subring A) (I : Ideal A₀) : Prop :=
  IsTopologicalRing A ∧ IsOpen (A₀ : Set A) ∧ @IsAdic A₀ _ (τ.induced A₀.subtype) I

def IsHuberRing (A : Type*) [CommRing A] [τ : TopologicalSpace A] : Prop :=
  IsTopologicalRing A ∧
    ∃ (A₀ : Subring A) (I : Ideal A₀),
      IsOpen (A₀ : Set A) ∧ I.FG ∧ @IsAdic A₀ _ (τ.induced A₀.subtype) I

def IsTateRing (A : Type*) [CommRing A] [TopologicalSpace A] : Prop :=
  IsHuberRing A ∧ ∃ u : Aˣ, IsTopologicallyNilpotent (u : A)

def IsLinearlyAdicRing (A : Type*) [CommRing A] [τ : TopologicalSpace A] : Prop :=
  IsTopologicalRing A ∧
    ∃ (A₀ : Subring A) (I : Ideal A₀),
      IsOpen (A₀ : Set A) ∧ @IsAdic A₀ _ (τ.induced A₀.subtype) I

def IsCompleteHuberUniformity {A : Type*} [CommRing A] (u : UniformSpace A) : Prop :=
  @IsUniformAddGroup A u _ ∧
    @CompleteSpace A u ∧
    @T2Space A u.toTopologicalSpace ∧
    @IsHuberRing A _ u.toTopologicalSpace

def IsCompleteLinearlyAdicUniformity {A : Type*} [CommRing A] (u : UniformSpace A) : Prop :=
  @IsUniformAddGroup A u _ ∧
    @CompleteSpace A u ∧
    @T2Space A u.toTopologicalSpace ∧
    @IsLinearlyAdicRing A _ u.toTopologicalSpace

noncomputable def polyPartialSum {R : Type*} [CommRing R] (f : PowerSeries R) (N : ℕ) :
    PowerSeries R :=
  ∑ k ∈ Finset.range N, PowerSeries.monomial k (PowerSeries.coeff k f)

def HasHuberAxioms (p : ℕ) [Fact p.Prime]
    (reqComplete reqT2 reqContC reqNilpX : Bool) : Prop :=
  ∃ u : UniformSpace (PowerSeries ℚ_[p]),
    @IsUniformAddGroup (PowerSeries ℚ_[p]) u _ ∧
    @IsHuberRing (PowerSeries ℚ_[p]) _ u.toTopologicalSpace ∧
    (reqComplete = true → @CompleteSpace (PowerSeries ℚ_[p]) u) ∧
    (reqT2 = true → @T2Space (PowerSeries ℚ_[p]) u.toTopologicalSpace) ∧
    (reqContC = true →
      @Continuous ℚ_[p] (PowerSeries ℚ_[p]) inferInstance u.toTopologicalSpace
        (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p])) ∧
    (reqNilpX = true →
      @IsTopologicallyNilpotent (PowerSeries ℚ_[p]) _ u.toTopologicalSpace PowerSeries.X)

noncomputable def constIntRingOfDef (p : ℕ) [Fact p.Prime] : Subring (PowerSeries ℚ_[p]) where
  carrier := {f | ‖PowerSeries.constantCoeff f‖ ≤ 1}
  mul_mem' {f g} hf hg :=
    ((congrArg norm (map_mul PowerSeries.constantCoeff f g)).trans
      (norm_mul _ _)).trans_le (mul_le_one₀ hf (norm_nonneg _) hg)
  one_mem' := ((congrArg norm (map_one PowerSeries.constantCoeff)).trans norm_one).le
  add_mem' {f g} hf hg :=
    (congrArg norm (map_add PowerSeries.constantCoeff f g)).trans_le
      ((Padic.nonarchimedean _ _).trans (max_le hf hg))
  zero_mem' :=
    ((congrArg norm (map_zero PowerSeries.constantCoeff)).trans norm_zero).trans_le zero_le_one
  neg_mem' {f} hf :=
    ((congrArg norm (map_neg PowerSeries.constantCoeff f)).trans (norm_neg _)).trans_le hf

noncomputable def intPowerSeriesSubring (p : ℕ) [Fact p.Prime] : Subring (PowerSeries ℚ_[p]) where
  carrier := {f | ∀ n : ℕ, ‖PowerSeries.coeff n f‖ ≤ 1}
  mul_mem' {f g} hf hg n :=
    (congrArg norm (PowerSeries.coeff_mul n f g)).trans_le
      (Finset.sum_induction _ (fun x : ℚ_[p] => ‖x‖ ≤ 1)
        (fun a b ha hb => (Padic.nonarchimedean a b).trans (max_le ha hb))
        (norm_zero.trans_le zero_le_one)
        (fun ij _ => (norm_mul _ _).trans_le (mul_le_one₀ (hf ij.1) (norm_nonneg _) (hg ij.2))))
  one_mem' n :=
    (congrArg norm (PowerSeries.coeff_one n (R := ℚ_[p]))).trans_le
      (if h : n = 0 then (congrArg norm (if_pos h)).trans_le norm_one.le
       else (congrArg norm (if_neg h)).trans_le (norm_zero.trans_le zero_le_one))
  add_mem' {f g} hf hg n :=
    (congrArg norm (map_add (PowerSeries.coeff n) f g)).trans_le
      ((Padic.nonarchimedean _ _).trans (max_le (hf n) (hg n)))
  zero_mem' n :=
    ((congrArg norm (map_zero (PowerSeries.coeff n))).trans norm_zero).trans_le zero_le_one
  neg_mem' {f} hf n :=
    ((congrArg norm (map_neg (PowerSeries.coeff n) f)).trans (norm_neg _)).trans_le (hf n)

noncomputable def boundedPowerSeriesSubring (p : ℕ) [Fact p.Prime] :
    Subring (PowerSeries ℚ_[p]) where
  carrier := {f | ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖PowerSeries.coeff n f‖ ≤ B}
  mul_mem' {f g} := fun ⟨Bf, hBf0, hBf⟩ ⟨Bg, hBg0, hBg⟩ =>
    ⟨Bf * Bg, mul_nonneg hBf0 hBg0, fun n =>
      (congrArg norm (PowerSeries.coeff_mul n f g)).trans_le
        (Finset.sum_induction _ (fun x : ℚ_[p] => ‖x‖ ≤ Bf * Bg)
          (fun a b ha hb => (Padic.nonarchimedean a b).trans (max_le ha hb))
          (norm_zero.trans_le (mul_nonneg hBf0 hBg0))
          (fun ij _ => (norm_mul _ _).trans_le
            (mul_le_mul (hBf ij.1) (hBg ij.2) (norm_nonneg _) hBf0)))⟩
  one_mem' := ⟨1, zero_le_one, (intPowerSeriesSubring p).one_mem⟩
  add_mem' {f g} := fun ⟨Bf, hBf0, hBf⟩ ⟨Bg, _, hBg⟩ =>
    ⟨max Bf Bg, le_max_of_le_left hBf0, fun n =>
      (congrArg norm (map_add (PowerSeries.coeff n) f g)).trans_le
        ((Padic.nonarchimedean _ _).trans (max_le_max (hBf n) (hBg n)))⟩
  zero_mem' := ⟨0, le_rfl, fun n =>
    ((congrArg norm (map_zero (PowerSeries.coeff n))).trans norm_zero).le⟩
  neg_mem' {f} := fun ⟨Bf, hBf0, hBf⟩ =>
    ⟨Bf, hBf0, fun n =>
      ((congrArg norm (map_neg (PowerSeries.coeff n) f)).trans (norm_neg _)).trans_le (hBf n)⟩

def HasWeightedCoeffDecay (p : ℕ) [Fact p.Prime] (m : ℕ) (f : PowerSeries ℚ_[p]) : Prop :=
  Filter.Tendsto
    (fun n : ℕ =>
      if m = 0 then ‖PowerSeries.coeff n f‖
      else ‖PowerSeries.coeff n f‖ ^ m * ((p : ℝ)⁻¹) ^ n)
    Filter.atTop (nhds 0)

theorem hasWeightedCoeffDecay_subring_closure (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    HasWeightedCoeffDecay p m 0 ∧
    HasWeightedCoeffDecay p m 1 ∧
    (∀ {f : PowerSeries ℚ_[p]}, HasWeightedCoeffDecay p m f → HasWeightedCoeffDecay p m (-f)) ∧
    (∀ {f g : PowerSeries ℚ_[p]}, HasWeightedCoeffDecay p m f → HasWeightedCoeffDecay p m g →
      HasWeightedCoeffDecay p m (f + g)) ∧
    (∀ {f g : PowerSeries ℚ_[p]}, HasWeightedCoeffDecay p m f → HasWeightedCoeffDecay p m g →
      HasWeightedCoeffDecay p m (f * g)) := by
  sorry

noncomputable def tatePowerSeriesSubring (p : ℕ) [Fact p.Prime] : Subring (PowerSeries ℚ_[p]) where
  carrier := {f | HasWeightedCoeffDecay p 0 f}
  mul_mem' hf hg := (hasWeightedCoeffDecay_subring_closure p 0).2.2.2.2 hf hg
  one_mem' := (hasWeightedCoeffDecay_subring_closure p 0).2.1
  add_mem' hf hg := (hasWeightedCoeffDecay_subring_closure p 0).2.2.2.1 hf hg
  zero_mem' := (hasWeightedCoeffDecay_subring_closure p 0).1
  neg_mem' hf := (hasWeightedCoeffDecay_subring_closure p 0).2.2.1 hf

noncomputable def tateIntSubring (p : ℕ) [Fact p.Prime] : Subring (PowerSeries ℚ_[p]) :=
  intPowerSeriesSubring p ⊓ tatePowerSeriesSubring p

noncomputable def openDiscAffinoidSubring (p : ℕ) [Fact p.Prime] (m : ℕ) :
    Subring (PowerSeries ℚ_[p]) where
  carrier := {f | HasWeightedCoeffDecay p m f}
  mul_mem' hf hg := (hasWeightedCoeffDecay_subring_closure p m).2.2.2.2 hf hg
  one_mem' := (hasWeightedCoeffDecay_subring_closure p m).2.1
  add_mem' hf hg := (hasWeightedCoeffDecay_subring_closure p m).2.2.2.1 hf hg
  zero_mem' := (hasWeightedCoeffDecay_subring_closure p m).1
  neg_mem' hf := (hasWeightedCoeffDecay_subring_closure p m).2.2.1 hf

theorem unit_adic_ringOfDefinition_localization {A : Type*} [CommRing A] [TopologicalSpace A]
    {A₀ : Subring A} {x : A₀}
    (hDef : IsRingOfDefinitionWithIdeal A A₀ (Ideal.span ({x} : Set A₀)))
    (_hx : IsUnit (x : A)) (a : A) :
    ∃ m : ℕ, (x : A) ^ m * a ∈ A₀ := by
  sorry

theorem huber_automatic_tate_reduction {K A : Type*} [NontriviallyNormedField K] [CommRing A]
    [Algebra K A] [τ : TopologicalSpace A] {A₀ : Subring A} {I : Ideal A₀}
    (hDef : IsRingOfDefinitionWithIdeal A A₀ I)
    (hCont : Continuous (algebraMap K A)) {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) :
    ∃ (k : ℕ) (hπA : algebraMap K A (ϖ ^ k) ∈ A₀),
      1 ≤ k ∧
      (⟨algebraMap K A (ϖ ^ k), hπA⟩ : A₀) ∈ I ∧
      (∀ m : ℕ, IsOpen {a : A | ∃ y ∈ A₀, a = algebraMap K A (ϖ ^ k) ^ m * y}) ∧
      (∀ U ∈ nhds (0 : A),
        ∃ m : ℕ, {a : A | ∃ y ∈ A₀, a = algebraMap K A (ϖ ^ k) ^ m * y} ⊆ U) ∧
      IsRingOfDefinitionWithIdeal A A₀
        (Ideal.span ({(⟨algebraMap K A (ϖ ^ k), hπA⟩ : A₀)} : Set A₀)) ∧
      (∀ a : A, ∃ m : ℕ, algebraMap K A (ϖ ^ k) ^ m * a ∈ A₀) ∧
      IsTateRing A := by
  sorry

theorem huber_isTateRing_of_continuous_C (p : ℕ) [hp : Fact p.Prime]
    [TopologicalSpace (PowerSeries ℚ_[p])]
    (hHub : IsHuberRing (PowerSeries ℚ_[p]))
    (hCont : Continuous (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p])) :
    IsTateRing (PowerSeries ℚ_[p]) := by
  sorry

theorem automatic_continuous_constantCoeff {K : Type*} [NontriviallyNormedField K]
    (u : UniformSpace (PowerSeries K))
    (hLin : IsCompleteLinearlyAdicUniformity u)
    (hCont : @Continuous K (PowerSeries K) inferInstance u.toTopologicalSpace
      (PowerSeries.C : K →+* PowerSeries K)) :
    @Continuous (PowerSeries K) K u.toTopologicalSpace inferInstance PowerSeries.constantCoeff := by
  sorry

theorem automatic_continuous_coeff {K : Type*} [NontriviallyNormedField K]
    (u : UniformSpace (PowerSeries K))
    (hLin : IsCompleteLinearlyAdicUniformity u)
    (hCont : @Continuous K (PowerSeries K) inferInstance u.toTopologicalSpace
      (PowerSeries.C : K →+* PowerSeries K))
    (n : ℕ) :
    @Continuous (PowerSeries K) K u.toTopologicalSpace inferInstance (PowerSeries.coeff n) := by
  sorry

theorem no_complete_huber_topology_mvPowerSeries (σ K : Type*) [Finite σ] [hσ : Nonempty σ]
    [NontriviallyNormedField K] :
    ¬ ∃ u : UniformSpace (MvPowerSeries σ K),
        IsCompleteHuberUniformity u ∧
        @Continuous K (MvPowerSeries σ K) inferInstance u.toTopologicalSpace
          (MvPowerSeries.C : K →+* MvPowerSeries σ K) := by
  sorry

theorem no_complete_linearlyAdic_topology_valued (K : Type*) [NontriviallyNormedField K] :
    ¬ ∃ u : UniformSpace (PowerSeries K),
        IsCompleteLinearlyAdicUniformity u ∧
        @Continuous K (PowerSeries K) inferInstance u.toTopologicalSpace
          (PowerSeries.C : K →+* PowerSeries K) := by
  sorry

theorem no_complete_huber_topology_valued (K : Type*) [NontriviallyNormedField K] :
    ¬ ∃ u : UniformSpace (PowerSeries K),
        IsCompleteHuberUniformity u ∧
        @Continuous K (PowerSeries K) inferInstance u.toTopologicalSpace
          (PowerSeries.C : K →+* PowerSeries K) := by
  sorry

theorem no_complete_huber_topology_padic (p : ℕ) [Fact p.Prime] :
    ¬ ∃ u : UniformSpace (PowerSeries ℚ_[p]),
        IsCompleteHuberUniformity u ∧
        @Continuous ℚ_[p] (PowerSeries ℚ_[p]) inferInstance u.toTopologicalSpace
          (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) := by
  sorry

theorem no_complete_ultrametric_normedRing_powerSeries (K : Type*) [NontriviallyNormedField K]
    (B : Type*) [NormedCommRing B] [IsUltrametricDist B] [CompleteSpace B]
    (e : PowerSeries K ≃+* B) :
    ¬ Continuous ((e : PowerSeries K →+* B).comp (PowerSeries.C : K →+* PowerSeries K)) := by
  sorry

theorem no_huber_topology_continuous_coeff (K : Type*) [NontriviallyNormedField K] :
    ¬ ∃ τ : TopologicalSpace (PowerSeries K),
        @IsHuberRing (PowerSeries K) _ τ ∧
        @Continuous K (PowerSeries K) inferInstance τ (PowerSeries.C : K →+* PowerSeries K) ∧
        ∀ n : ℕ, @Continuous (PowerSeries K) K τ inferInstance (PowerSeries.coeff n) := by
  sorry

theorem no_huber_topology_term_tendsto_zero (K : Type*) [NontriviallyNormedField K] :
    ¬ ∃ τ : TopologicalSpace (PowerSeries K),
        @T2Space (PowerSeries K) τ ∧
        @IsHuberRing (PowerSeries K) _ τ ∧
        @Continuous K (PowerSeries K) inferInstance τ (PowerSeries.C : K →+* PowerSeries K) ∧
        ∀ f : PowerSeries K,
          Filter.Tendsto
            (fun n : ℕ => PowerSeries.C (PowerSeries.coeff n f) * PowerSeries.X ^ n)
            Filter.atTop (@nhds (PowerSeries K) τ 0) := by
  sorry

theorem no_huber_topology_partialSum_tendsto (K : Type*) [NontriviallyNormedField K] :
    ¬ ∃ τ : TopologicalSpace (PowerSeries K),
        @T2Space (PowerSeries K) τ ∧
        @IsHuberRing (PowerSeries K) _ τ ∧
        @Continuous K (PowerSeries K) inferInstance τ (PowerSeries.C : K →+* PowerSeries K) ∧
        ∀ f : PowerSeries K,
          Filter.Tendsto (polyPartialSum f) Filter.atTop (@nhds (PowerSeries K) τ f) := by
  sorry

theorem productTopology_properties_and_not_huber (p : ℕ) [Fact p.Prime] :
    let u : UniformSpace (PowerSeries ℚ_[p]) :=
      UniformSpace.comap (fun (f : PowerSeries ℚ_[p]) (n : ℕ) => PowerSeries.coeff n f)
        (Pi.uniformSpace fun _ : ℕ => ℚ_[p])
    @IsUniformAddGroup (PowerSeries ℚ_[p]) u _ ∧
    @CompleteSpace (PowerSeries ℚ_[p]) u ∧
    @T2Space (PowerSeries ℚ_[p]) u.toTopologicalSpace ∧
    @IsTopologicalRing (PowerSeries ℚ_[p]) u.toTopologicalSpace _ ∧
    @Topology.IsInducing ℚ_[p] (PowerSeries ℚ_[p]) inferInstance u.toTopologicalSpace
      (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) ∧
    (∀ n : ℕ, @Continuous (PowerSeries ℚ_[p]) ℚ_[p] u.toTopologicalSpace inferInstance
      (PowerSeries.coeff n)) ∧
    @IsTopologicallyNilpotent (PowerSeries ℚ_[p]) _ u.toTopologicalSpace PowerSeries.X ∧
    (∀ f : PowerSeries ℚ_[p],
      Filter.Tendsto (polyPartialSum f) Filter.atTop
        (@nhds (PowerSeries ℚ_[p]) u.toTopologicalSpace f)) ∧
    ¬ @IsHuberRing (PowerSeries ℚ_[p]) _ u.toTopologicalSpace ∧
    ¬ @IsLinearlyAdicRing (PowerSeries ℚ_[p]) _ u.toTopologicalSpace := by
  sorry

theorem exists_incomplete_hausdorff_tate_huber_topology (p : ℕ) [hp : Fact p.Prime] :
    ∃ u : UniformSpace (PowerSeries ℚ_[p]),
      @IsUniformAddGroup (PowerSeries ℚ_[p]) u _ ∧
      @T2Space (PowerSeries ℚ_[p]) u.toTopologicalSpace ∧
      @IsTateRing (PowerSeries ℚ_[p]) _ u.toTopologicalSpace ∧
      @Topology.IsInducing ℚ_[p] (PowerSeries ℚ_[p]) inferInstance u.toTopologicalSpace
        (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) ∧
      @IsTopologicallyNilpotent (PowerSeries ℚ_[p]) _ u.toTopologicalSpace PowerSeries.X ∧
      ¬ @CompleteSpace (PowerSeries ℚ_[p]) u ∧
      ¬ (∀ n : ℕ, @Continuous (PowerSeries ℚ_[p]) ℚ_[p] u.toTopologicalSpace inferInstance
          (PowerSeries.coeff n)) ∧
      ¬ (∀ f : PowerSeries ℚ_[p],
          Filter.Tendsto (polyPartialSum f) Filter.atTop
            (@nhds (PowerSeries ℚ_[p]) u.toTopologicalSpace f)) := by
  sorry

theorem nonHausdorffTopology_complete_tate_huber (p : ℕ) [hp : Fact p.Prime] :
    let u : UniformSpace (PowerSeries ℚ_[p]) :=
      UniformSpace.comap (PowerSeries.constantCoeff : PowerSeries ℚ_[p] →+* ℚ_[p])
        inferInstance
    @IsUniformAddGroup (PowerSeries ℚ_[p]) u _ ∧
    @CompleteSpace (PowerSeries ℚ_[p]) u ∧
    ¬ @T2Space (PowerSeries ℚ_[p]) u.toTopologicalSpace ∧
    @IsTateRing (PowerSeries ℚ_[p]) _ u.toTopologicalSpace ∧
    @Topology.IsInducing ℚ_[p] (PowerSeries ℚ_[p]) inferInstance u.toTopologicalSpace
      (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) ∧
    @IsTopologicallyNilpotent (PowerSeries ℚ_[p]) _ u.toTopologicalSpace PowerSeries.X ∧
    ∃ hpMem : (PowerSeries.C (p : ℚ_[p]) : PowerSeries ℚ_[p]) ∈ constIntRingOfDef p,
      @IsRingOfDefinitionWithIdeal (PowerSeries ℚ_[p]) _ u.toTopologicalSpace
        (constIntRingOfDef p)
        (Ideal.span ({(⟨PowerSeries.C (p : ℚ_[p]), hpMem⟩ : constIntRingOfDef p)} :
          Set (constIntRingOfDef p))) := by
  sorry

theorem xAdicTopology_complete_hausdorff_huber (p : ℕ) [Fact p.Prime] :
    ∃ u : UniformSpace (PowerSeries ℚ_[p]),
    u.toTopologicalSpace =
      (Ideal.span ({PowerSeries.X} : Set (PowerSeries ℚ_[p]))).adicTopology ∧
    IsCompleteHuberUniformity u ∧
    @IsTopologicallyNilpotent (PowerSeries ℚ_[p]) _ u.toTopologicalSpace PowerSeries.X ∧
    (∀ f : PowerSeries ℚ_[p],
      Filter.Tendsto (polyPartialSum f) Filter.atTop
        (@nhds (PowerSeries ℚ_[p]) u.toTopologicalSpace f)) ∧
    ¬ @IsTateRing (PowerSeries ℚ_[p]) _ u.toTopologicalSpace ∧
    ¬ @Continuous ℚ_[p] (PowerSeries ℚ_[p]) inferInstance u.toTopologicalSpace
        (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) := by
  sorry

theorem discreteTopology_complete_hausdorff_huber (p : ℕ) [Fact p.Prime] :
    IsCompleteHuberUniformity (⊥ : UniformSpace (PowerSeries ℚ_[p])) ∧
    ¬ @IsTopologicallyNilpotent (PowerSeries ℚ_[p]) _ (⊥ : TopologicalSpace (PowerSeries ℚ_[p]))
        PowerSeries.X ∧
    ¬ @IsTateRing (PowerSeries ℚ_[p]) _ (⊥ : TopologicalSpace (PowerSeries ℚ_[p])) ∧
    ¬ @Continuous ℚ_[p] (PowerSeries ℚ_[p]) inferInstance (⊥ : TopologicalSpace (PowerSeries ℚ_[p]))
        (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) := by
  sorry

theorem hasHuberAxioms_iff (p : ℕ) [Fact p.Prime]
    (reqComplete reqT2 reqContC reqNilpX : Bool) :
    HasHuberAxioms p reqComplete reqT2 reqContC reqNilpX ↔
      ¬ (reqComplete = true ∧ reqT2 = true ∧ reqContC = true) := by
  sorry

noncomputable def intPowerSeriesMaxIdeal (p : ℕ) [Fact p.Prime] :
    Ideal (intPowerSeriesSubring p) :=
  Ideal.span
    ({(⟨PowerSeries.C (p : ℚ_[p]), fun n =>
        (congrArg norm (PowerSeries.coeff_C n (p : ℚ_[p]))).trans_le
          (if h : n = 0 then (congrArg norm (if_pos h)).trans_le Padic.norm_p_lt_one.le
           else (congrArg norm (if_neg h)).trans_le (norm_zero.trans_le zero_le_one))⟩ :
        intPowerSeriesSubring p),
      ⟨PowerSeries.X, fun n =>
        (congrArg norm (PowerSeries.coeff_X n (R := ℚ_[p]))).trans_le
          (if h : n = 1 then (congrArg norm (if_pos h)).trans_le norm_one.le
           else (congrArg norm (if_neg h)).trans_le (norm_zero.trans_le zero_le_one))⟩} :
      Set (intPowerSeriesSubring p))

theorem intPowerSeries_pXAdic_huber_and_obstruction (p : ℕ) [hp : Fact p.Prime] :
    (∃ u : UniformSpace (intPowerSeriesSubring p),
      u.toTopologicalSpace = (intPowerSeriesMaxIdeal p).adicTopology ∧
      IsCompleteHuberUniformity u ∧
      ¬ @IsTateRing (intPowerSeriesSubring p) _ u.toTopologicalSpace) ∧
    ¬ ∃ τ : TopologicalSpace (PowerSeries ℚ_[p]),
        @IsRingOfDefinitionWithIdeal (PowerSeries ℚ_[p]) _ τ
          (intPowerSeriesSubring p) (intPowerSeriesMaxIdeal p) := by
  sorry

theorem subring_of_bounded_not_pAdic_ringOfDefinition (p : ℕ) [hp : Fact p.Prime] :
    tateIntSubring p ≤ boundedPowerSeriesSubring p ∧
    intPowerSeriesSubring p ≤ boundedPowerSeriesSubring p ∧
    ∀ (A₀ : Subring (PowerSeries ℚ_[p]))
      (hpA : (PowerSeries.C (p : ℚ_[p]) : PowerSeries ℚ_[p]) ∈ A₀),
      A₀ ≤ boundedPowerSeriesSubring p →
      ¬ ∃ τ : TopologicalSpace (PowerSeries ℚ_[p]),
          @IsRingOfDefinitionWithIdeal (PowerSeries ℚ_[p]) _ τ A₀
            (Ideal.span ({(⟨PowerSeries.C (p : ℚ_[p]), hpA⟩ : A₀)} : Set A₀)) := by
  sorry

theorem boundedPowerSeries_complete_tate_huber (p : ℕ) [hp : Fact p.Prime] :
    boundedPowerSeriesSubring p < ⊤ ∧
    ∃ (u : UniformSpace (boundedPowerSeriesSubring p))
      (embC : ℚ_[p] →+* boundedPowerSeriesSubring p)
      (hX : (PowerSeries.X : PowerSeries ℚ_[p]) ∈ boundedPowerSeriesSubring p),
      (∀ c : ℚ_[p], (embC c).1 = PowerSeries.C c) ∧
      IsCompleteHuberUniformity u ∧
      @IsTateRing (boundedPowerSeriesSubring p) _ u.toTopologicalSpace ∧
      @Topology.IsInducing ℚ_[p] (boundedPowerSeriesSubring p) inferInstance
        u.toTopologicalSpace embC ∧
      ¬ @IsTopologicallyNilpotent (boundedPowerSeriesSubring p) _ u.toTopologicalSpace
          ⟨PowerSeries.X, hX⟩ := by
  sorry

theorem tatePowerSeries_complete_tate_huber (p : ℕ) [Fact p.Prime] :
    tatePowerSeriesSubring p < boundedPowerSeriesSubring p ∧
    ∃ (u : UniformSpace (tatePowerSeriesSubring p))
      (embC : ℚ_[p] →+* tatePowerSeriesSubring p)
      (hX : (PowerSeries.X : PowerSeries ℚ_[p]) ∈ tatePowerSeriesSubring p),
      (∀ c : ℚ_[p], (embC c).1 = PowerSeries.C c) ∧
      IsCompleteHuberUniformity u ∧
      @IsTateRing (tatePowerSeriesSubring p) _ u.toTopologicalSpace ∧
      @Topology.IsInducing ℚ_[p] (tatePowerSeriesSubring p) inferInstance
        u.toTopologicalSpace embC ∧
      ¬ @IsTopologicallyNilpotent (tatePowerSeriesSubring p) _ u.toTopologicalSpace
          ⟨PowerSeries.X, hX⟩ := by
  sorry

theorem openDiscAffinoid_complete_tate_huber (p : ℕ) [hp : Fact p.Prime] :
    (∃ f : PowerSeries ℚ_[p], ∀ m : ℕ, 1 ≤ m → f ∉ openDiscAffinoidSubring p m) ∧
    ∀ m : ℕ, 1 ≤ m →
      intPowerSeriesSubring p ≤ openDiscAffinoidSubring p m ∧
      boundedPowerSeriesSubring p ≤ openDiscAffinoidSubring p m ∧
      tatePowerSeriesSubring p ≤ openDiscAffinoidSubring p m ∧
      PowerSeries.C (p : ℚ_[p])⁻¹ * PowerSeries.X ^ m ∈ openDiscAffinoidSubring p m ∧
      ∃ (u : UniformSpace (openDiscAffinoidSubring p m))
        (embC : ℚ_[p] →+* openDiscAffinoidSubring p m)
        (hX : (PowerSeries.X : PowerSeries ℚ_[p]) ∈ openDiscAffinoidSubring p m),
        (∀ c : ℚ_[p], (embC c).1 = PowerSeries.C c) ∧
        IsCompleteHuberUniformity u ∧
        @IsTateRing (openDiscAffinoidSubring p m) _ u.toTopologicalSpace ∧
        @Topology.IsInducing ℚ_[p] (openDiscAffinoidSubring p m) inferInstance
          u.toTopologicalSpace embC ∧
        @IsTopologicallyNilpotent (openDiscAffinoidSubring p m) _ u.toTopologicalSpace
          ⟨PowerSeries.X, hX⟩ := by
  sorry

end Mathoverflow436946

end
