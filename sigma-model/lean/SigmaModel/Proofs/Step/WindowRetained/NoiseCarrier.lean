module

public import SigmaModel.Proofs.Step.WindowRetained.NoiseRelabel
public import SigmaModel.Statements.Step.LowMomentsAssembly

/-! Relabeling the retained polynomials onto any complete finite Gaussian carrier,
LowWindowRetainedBound, L2040–L2048. -/

public section

namespace SigmaModel.WindowRetained

variable {A X Y : Type}

private theorem leg_range_of_noise_range (f : A → X) (J : Finset (Leg X Y))
    (hJ : ∀ x, Leg.noise x ∈ J → x ∈ Set.range f)
    (a : Leg X Y) (ha : a ∈ J) : a ∈ Set.range (noiseLegMap (Y := Y) f) := by
  cases a with
  | pole => exact ⟨.pole, rfl⟩
  | out y => exact ⟨.out y, rfl⟩
  | noise x =>
    obtain ⟨b, hb⟩ := hJ x ha
    exact ⟨.noise b, congrArg Leg.noise hb⟩

/-- The finite polynomial representation of the window can use any injective labeling
of a carrier containing all retained noise sites. -/
theorem exists_noise_relabel_range (f : A → X) (hf : Function.Injective f)
    (J : Finset (Leg X Y)) (hJ : ∀ x, Leg.noise x ∈ J → x ∈ Set.range f)
    (F : Gram X Y) (p : MvPolynomial (Sym2 (Leg X Y)) ℝ)
    (hp : (p : Gram X Y) = F.inWindow J) :
    ∃ q : MvPolynomial (Sym2 (Leg A Y)) ℝ, MvPolynomial.rename (noiseLetterMap f) q = p := by
  classical
  apply MvPolynomial.exists_rename_eq_of_vars_subset_range p _
    (Sym2.map.injective (noiseLegMap_injective hf))
  intro s hs
  obtain ⟨m, hm, hsm⟩ := (MvPolynomial.mem_vars_iff_mem_support s).mp hs
  have hc : MvPowerSeries.coeff m (F.inWindow J) ≠ 0 := by
    rw [← hp, MvPolynomial.coeff_coe]
    exact MvPolynomial.mem_support_iff.mp hm
  have hlegs : ∀ a ∈ s, a ∈ J := by
    change (if ∀ t ∈ m.support, ∀ a ∈ t, a ∈ J then MvPowerSeries.coeff m F else 0) ≠ 0 at hc
    split_ifs at hc with h
    · exact h s hsm
    · contradiction
  induction s using Sym2.ind with
  | _ a b =>
    obtain ⟨a', ha'⟩ := leg_range_of_noise_range f J hJ a (hlegs a (by simp))
    obtain ⟨b', hb'⟩ := leg_range_of_noise_range f J hJ b (hlegs b (by simp))
    exact ⟨s(a', b'), by simp [ha', hb']⟩

/-- Choose all the retained-order representatives in a single carrier. -/
theorem retained_polynomial_family [AddCommGroup X] [AddCommGroup Y]
    (hP : FormalWindowPolynomial.Stmt) (I : FormalInput X Y) (J : Finset (Leg X Y))
    (f : A → X) (hf : Function.Injective f)
    (hJ : ∀ x, Leg.noise x ∈ J → x ∈ Set.range f) :
    ∃ p : Y → ℕ → MvPolynomial (Sym2 (Leg A Y)) ℝ, ∀ o k, k ≤ 5 →
      (MvPolynomial.rename (noiseLetterMap f) (p o k) : Gram X Y) =
        (I.term k o).inWindow J := by
  classical
  have he (o : Y) (k : ℕ) : ∃ q : MvPolynomial (Sym2 (Leg A Y)) ℝ,
      k ≤ 5 → (MvPolynomial.rename (noiseLetterMap f) q : Gram X Y) =
        (I.term k o).inWindow J := by
    by_cases hk : k ≤ 5
    · obtain ⟨p, hp⟩ := hP X Y I o k J hk
      obtain ⟨q, hq⟩ := exists_noise_relabel_range f hf J hJ _ p hp
      exact ⟨q, fun _ => by rw [hq, hp]⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose p hp using he
  exact ⟨p, hp⟩

end SigmaModel.WindowRetained
