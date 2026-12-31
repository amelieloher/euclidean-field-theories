module

public import SigmaModel.Proofs.Exp.ResidualTerms.Geometry
public import SigmaModel.Proofs.Loc.SiteSums.Geometry
public import SigmaModel.Proofs.Tools.JetLe.Basic
public import SigmaModel.Defs.Step.Restore
public import SigmaModel.Proofs.Step.NominalFold.FamilyBounds

/-! # Retained-key estimates and exponential tails (L7062–L7071). -/

public section

namespace SigmaModel.CountTransfer

open Classical

variable {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G] {n : ℕ}

private abbrev Key (G : Type) := Finset G × Finset (EdgeOf G)

private noncomputable def retainedKeys (T : Periods G) (M A : ℕ) (o : G) :
    Finset (Key G) :=
  let B := ResidualWalks.graphBall T (3 * (M * A)) o
  B.powerset ×ˢ (B ×ˢ (Finset.univ : Finset (Fin 2))).powerset

private theorem retainedKeys_card (T : Periods G) (M A : ℕ) (o : G) :
    (retainedKeys T M A o).card ≤ 2 ^ (3 * (2 * (3 * (M * A)) + 1) ^ 2) := by
  let B := ResidualWalks.graphBall T (3 * (M * A)) o
  have hB := ResidualWalks.graphBall_card T (3 * (M * A)) o
  simp only [retainedKeys, Finset.card_product, Finset.card_powerset,
    Finset.card_univ, Fintype.card_fin, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

private theorem retainedKeys_mem (T : Periods G) {M A : ℕ} (hM : 0 < M)
    (o : G) (k : Key G) (ho : o ∈ k.1) (hc : T.Connected k.1)
    (hE : T.sites k.2 ⊆ k.1) (hk : T.load M k.1 ≤ A) :
    k ∈ retainedKeys T M A o := by
  have hl := LocSiteSums.load_pos_of_connected T hM hc ⟨o, ho⟩
  have hP (x : G) (hx : x ∈ k.1) : x ∈ ResidualWalks.graphBall T (3 * (M * A)) o :=
    (ResidualWalks.graphBall_mem T).mpr
      ((LocSiteSums.graphDist_le_of_load T hl rfl ho hx).trans (by gcongr))
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_powerset.mpr hP, Finset.mem_powerset.mpr ?_⟩
  intro e he
  exact Finset.mem_product.mpr ⟨hP _ (hE
    (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he))), Finset.mem_univ _⟩

/-- A uniformly small retained-key jet bound and a stronger weighted bound control the full list. -/
theorem normLe_of_retained {T : Periods G} {r M A : ℕ} {u p N τ : ℝ}
    [Nonempty (Sph n)] (hM : 0 < M) (hu : 0 < u) (hp : 0 ≤ p) (hτ : 0 ≤ τ)
    {F : TermFamily 𝕜 n G} (hF : F.NormLe T r M u (p + 1) N)
    (hS : ∀ o P E, F o P E ≠ 0 → o ∈ P ∧ T.Connected P ∧ T.sites E ⊆ P)
    (hJ : ∀ o P E, T.load M P ≤ A → T.JetLe r u o E (F o P E) τ) :
    F.NormLe T r M u p
      ((2 : ℝ) ^ (3 * (2 * (3 * (M * A)) + 1) ^ 2) * Real.exp (p * A) * τ +
        Real.exp (-(A : ℝ)) * N) := by
  obtain ⟨b, hb, hsum⟩ := hF
  let c (o : G) (k : Key G) :=
    if T.load M k.1 ≤ A then
      if k ∈ retainedKeys T M A o then τ else 0
    else b o k.1 k.2
  refine ⟨fun o P E => c o (P, E), ?_, ?_⟩
  · intro o P E
    change T.JetLe r u o E (F o P E) (c o (P, E))
    dsimp only [c]
    split_ifs with hload hkey
    · exact hJ o P E hload
    · have hz : F o P E = 0 := by
        by_contra hne
        obtain ⟨ho, hc, he⟩ := hS o P E hne
        exact hkey (retainedKeys_mem T hM o (P, E) ho hc he hload)
      rw [hz]
      exact Tools.jetLe_zero
    · exact hb o P E
  intro o S
  have hb0 (k : Key G) : 0 ≤ b o k.1 k.2 := by
    let q : Config G n := fun _ => Classical.choice inferInstance
    refine (norm_nonneg _).trans (Tools.jetLe_value (hb o k.1 k.2) hu q ?_)
    intro e he
    simp only [Periods.diff, q, sub_self, norm_zero]
    positivity
  let w (k : Key G) := Real.exp (p * T.load M k.1)
  let w' (k : Key G) := Real.exp ((p + 1) * T.load M k.1)
  have hpt (k : Key G) : w k * c o k ≤
      (if k ∈ retainedKeys T M A o then Real.exp (p * A) * τ else 0) +
        Real.exp (-(A : ℝ)) * (w' k * b o k.1 k.2) := by
    by_cases hload : T.load M k.1 ≤ A
    · by_cases hkey : k ∈ retainedKeys T M A o
      · simp only [c, ite_eq_left hload, ite_eq_left hkey]
        have hw : w k ≤ Real.exp (p * A) := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hload) hp)
        exact (mul_le_mul_of_nonneg_right hw hτ).trans (le_add_of_nonneg_right
          (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (hb0 k))))
      · simp only [c, ite_eq_left hload, ite_eq_right hkey, mul_zero, zero_add]
        exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (hb0 k))
    · simp only [c, ite_eq_right hload]
      have he : w k ≤ Real.exp (-(A : ℝ)) * w' k := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hA : (A : ℝ) ≤ T.load M k.1 := by exact_mod_cast (le_of_not_ge hload)
        linarith
      refine (mul_le_mul_of_nonneg_right he (hb0 k)).trans ?_
      rw [mul_assoc]
      exact le_add_of_nonneg_left (by split_ifs <;> positivity)
  calc
    _ ≤ ∑ k ∈ S, ((if k ∈ retainedKeys T M A o then Real.exp (p * A) * τ else 0) +
        Real.exp (-(A : ℝ)) * (w' k * b o k.1 k.2)) := Finset.sum_le_sum fun k _ => hpt k
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      apply add_le_add ?_ (mul_le_mul_of_nonneg_left (hsum o S) (Real.exp_nonneg _))
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc := (Finset.card_le_card
        (s := S.filter (· ∈ retainedKeys T M A o)) (t := retainedKeys T M A o)
        (fun k hk => (Finset.mem_filter.mp hk).2)).trans (retainedKeys_card T M A o)
      have hc' : ((S.filter (· ∈ retainedKeys T M A o)).card : ℝ) ≤
          (2 : ℝ) ^ (3 * (2 * (3 * (M * A)) + 1) ^ 2) := by exact_mod_cast hc
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hc' (mul_nonneg (Real.exp_nonneg _) hτ)

/-- A uniform retained-key tolerance suffices at a fixed scale.  The retained graph sites
are inside a ball whose radius and cardinality depend only on the chosen cutoff. -/
theorem retained_norm_transfer [Nonempty (Sph n)] (T : Periods G) (r M : ℕ)
    (u p N ε : ℝ) (hM : 0 < M) (hu : 0 < u) (hp : 0 ≤ p) (hε : 0 < ε) :
    ∃ (D K : ℕ) (τ : ℝ), 0 < τ ∧
      ∀ F : TermFamily 𝕜 n G, F.IsRegular T r M u (p + 1) N →
        (∀ Y P E, (T.sites E).card ≤ K →
          (∀ x ∈ T.sites E, T.graphDist x Y ≤ D) →
          T.JetLe r u Y E (F Y P E) τ) →
        F.NormLe T r M u p ε := by
  obtain ⟨A, hA⟩ := exists_nat_gt (2*N/ε)
  let J : ℝ := (2 : ℝ) ^ (3 * (2 * (3 * (M * A)) + 1) ^ 2) * Real.exp (p * A)
  let τ := ε / (2 * J)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hτ : 0 < τ := by dsimp [τ]; positivity
  refine ⟨3*(M*A), (2*(3*(M*A))+1)^2, τ, hτ, ?_⟩
  intro F hF hLow
  have htail : Real.exp (-(A : ℝ)) * N ≤ ε/2 := by
    rw [Real.exp_neg, ← div_eq_inv_mul]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have hA' : 2*N ≤ ε * (A : ℝ) := by
      have := (div_lt_iff₀ hε).mp hA
      linarith
    have he : (A : ℝ) ≤ Real.exp A := by linarith [Real.add_one_le_exp (A : ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left he hε.le]
  have h := normLe_of_retained (A := A) hM hu hp hτ.le hF.bound
    (fun Y P E h => by
      obtain ⟨ho, hS, hc⟩ := hF.supp Y P E h
      exact ⟨hS ho, hc, hS⟩) ?_
  · apply h.mono_budget
    change J * τ + Real.exp (-(A : ℝ)) * N ≤ ε
    have he : J * τ = ε / 2 := by dsimp [τ]; field_simp
    rw [he]
    linarith
  · intro Y P E hl
    by_cases hz : F Y P E = 0
    · rw [hz]
      exact Tools.jetLe_mono Tools.jetLe_zero hτ.le
    · obtain ⟨ho, hS, hc⟩ := hF.supp Y P E hz
      have hpos := LocSiteSums.load_pos_of_connected T hM hc ⟨Y,hS ho⟩
      have hd (x : G) (hx : x ∈ T.sites E) : T.graphDist x Y ≤ 3*(M*A) := by
        rw [ObsLoads.graphDist_symm]
        exact (LocSiteSums.graphDist_le_of_load T hpos rfl (hS ho) (hS hx)).trans (by gcongr)
      apply hLow Y P E _ hd
      exact (Finset.card_le_card (fun x hx => (ResidualWalks.graphBall_mem T).mpr
        (ObsLoads.graphDist_symm T x Y ▸ hd x hx))).trans
        (ResidualWalks.graphBall_card T _ Y)

end SigmaModel.CountTransfer

