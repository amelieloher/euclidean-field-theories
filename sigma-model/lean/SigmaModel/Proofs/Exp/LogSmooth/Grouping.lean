module

public import SigmaModel.Proofs.Exp.LogSmooth.Series
public import SigmaModel.Proofs.Exp.LogSmooth.Structural

/-! Regrouping summable rotation jets, for LogSmoothBounds (L1729–L1741). -/

public section

namespace SigmaModel.LogSmooth

open Bg.Polymer Filter Set
open scoped Classical Topology

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]
  {T : Periods G} {u : ℝ} {r : ℕ} {o : G} {E : Finset (EdgeOf G)}

private theorem jet_coeff_nonneg {J : Type} {f : J → Config G n → 𝕜} {b : J → ℕ → ℝ}
    (hu : 0 < u) (q : Config G n) (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u)
    (h : ∀ i k, k ≤ r → ∀ p, (∀ e ∈ E, ‖T.diff p e‖ < 4 * u) →
      ∀ A : Fin k → G → Skew n,
      (∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖) →
      ‖iteratedFDeriv ℝ k (fun z => f i (rotateSpins A z p)) 0
        (fun j => Pi.single j 1)‖ ≤ b i k) :
    ∀ i k, k ≤ r → 0 ≤ b i k := by
  intro i k hk
  refine (norm_nonneg _).trans (h i k hk q hq (fun _ _ => 0) ?_)
  intro j x v
  simp
  positivity

theorem rotate_good (_hu : 0 < u) (q : Config G n)
    (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u) (m : ℕ) (A : Fin m → G → Skew n) :
    ∀ᶠ z in 𝓝 (0 : Fin m → ℝ), ∀ e ∈ E, ‖T.diff (rotateSpins A z q) e‖ < 4 * u := by
  have hcont (x : G) : Continuous fun z : Fin m → ℝ => (rotateSpins A z q x : Amb n) := by
    have he : (fun z : Fin m → ℝ => (rotateSpins A z q x : Amb n)) =
        ObsJets.rotated 1 (q x) (ObsJets.parameterGenerator (fun j => A j x) 1) := by
      funext z
      rw [ObsJets.rotateSpins_ambient, ObsJets.rotated, ObsJets.parameterGenerator_apply]
      simp
    rw [he]
    exact (ObsJets.rotated_smooth (r := 0) _ _ _).continuous
  have he (e : {e // e ∈ E}) : ∀ᶠ z in 𝓝 (0 : Fin m → ℝ),
      ‖T.diff (rotateSpins A z q) e‖ < 4 * u := by
    have hc : Continuous fun z : Fin m → ℝ => ‖T.diff (rotateSpins A z q) e‖ :=
      ((hcont (T.tip e)).sub (hcont e.1.1)).norm
    apply hc.continuousAt.eventually_lt continuousAt_const
    simpa only [rotation_zero] using hq e e.2
  filter_upwards [Filter.eventually_all.mpr he] with z hz e he
  exact hz ⟨e, he⟩

/-- The smooth series theorem on a finite read set, with the original mixed directions. -/
theorem local_rotation_series {J : Type} {f : J → Config G n → 𝕜} {b : J → ℝ}
    (hu : 0 < u) (hb : Summable b) (hb0 : ∀ i, 0 ≤ b i)
    (hl : ∀ i, DependsOn (f i) (T.sites E : Set G))
    (hs : ∀ i p, (∀ e ∈ E, ‖T.diff p e‖ < 4 * u) →
      ∀ k (A : Fin k → G → Skew n), ContDiffAt ℝ r (fun z => f i (rotateSpins A z p)) 0)
    (hj : ∀ i, T.JetLe r u o E (f i) (b i))
    (q : Config G n) (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u)
    (m : ℕ) (A : Fin m → G → Skew n) :
    ContDiffAt ℝ r (fun z => ∑' i, f i (rotateSpins A z q)) 0 ∧
      (∀ k ≤ r, iteratedFDeriv ℝ k (fun z => ∑' i, f i (rotateSpins A z q)) 0 =
        ∑' i, iteratedFDeriv ℝ k (fun z => f i (rotateSpins A z q)) 0) ∧
      ∀ k ≤ r, Summable (fun i => iteratedFDeriv ℝ k (fun z => f i (rotateSpins A z q)) 0) := by
  classical
  let I := {x // x ∈ T.sites E}
  let extend (p : Config I n) : Config G n := fun x =>
    if hx : x ∈ T.sites E then p ⟨x, hx⟩ else q x
  let restr (p : Config G n) : Config I n := fun x => p x
  let good (p : Config I n) : Prop := ∀ e ∈ E, ‖T.diff (extend p) e‖ < 4 * u
  let f' (i : J) (p : Config I n) := f i (extend p)
  let B : Fin m → I → Skew n := fun j x => A j x
  let w := min u 1
  have hw : 0 < w ∧ w ≤ 1 := ⟨lt_min hu zero_lt_one, min_le_right _ _⟩
  have he (p : Config G n) : ∀ x ∈ T.sites E, extend (restr p) x = p x := by
    intro x hx
    simp [extend, restr, hx]
  have hr (z : Fin m → ℝ) : rotateSpins B z (restr q) = restr (rotateSpins A z q) := rfl
  have hg : ∀ᶠ z in 𝓝 (0 : Fin m → ℝ), good (rotateSpins B z (restr q)) := by
    filter_upwards [rotate_good hu q hq m A] with z hz
    intro e he'
    rw [hr, chord_local E (he _) e he']
    exact hz e he'
  have hres (i : J) : (fun z => f' i (rotateSpins B z (restr q))) =
      fun z => f i (rotateSpins A z q) := by
    funext z
    exact hl i (hr z ▸ he (rotateSpins A z q))
  have hpath (i : J) (p : Config I n) (k : ℕ) (D : Fin k → I → Skew n) :
      ∃ D' : Fin k → G → Skew n,
        (∀ j x, (∃ hx : x ∈ T.sites E, D' j x = D j ⟨x, hx⟩) ∨ D' j x = 0) ∧
        (fun z => f' i (rotateSpins D z p)) = fun z => f i (rotateSpins D' z (extend p)) := by
    let D' : Fin k → G → Skew n := fun j x =>
      if hx : x ∈ T.sites E then D j ⟨x, hx⟩ else 0
    refine ⟨D', fun j x => ?_, ?_⟩
    · by_cases hx : x ∈ T.sites E
      · exact Or.inl ⟨hx, by simp [D', hx]⟩
      · exact Or.inr (by simp [D', hx])
    · funext z
      apply hl i
      intro x hx
      change x ∈ T.sites E at hx
      simp [extend, D', rotateSpins, hx]
  have hsm (i : J) (p : Config I n) (hp : good p)
      (k : ℕ) (D : Fin k → I → Skew n) :
      ContDiffAt ℝ r (fun z => f' i (rotateSpins D z p)) 0 := by
    obtain ⟨D', _, hD'⟩ := hpath i p k D
    rw [hD']
    exact hs i (extend p) hp k D'
  have hbd (i : J) (p : Config I n) (hp : good p) (k : ℕ) (hk : k ≤ r)
      (D : Fin k → I → Skew n)
      (hD : ∀ j x v, ‖Matrix.toEuclideanLin (D j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w * ‖v‖) :
      ‖iteratedFDeriv ℝ k (fun z => f' i (rotateSpins D z p)) 0
        (fun j => Pi.single j 1)‖ ≤ b i := by
    obtain ⟨D', hD', he'⟩ := hpath i p k D
    rw [he']
    obtain ⟨a, ha, hj'⟩ := hj i
    have hnon (j : ℕ) (hj : j ≤ r) : 0 ≤ a j :=
      (norm_nonneg _).trans (hj' j hj (extend p) hp (fun _ _ => 0) (by
        intro j x v
        simp
        positivity))
    have hh : ∀ j x v, ‖Matrix.toEuclideanLin (D' j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖ := by
      intro j x v
      have hu' : u ≤ u * (1 + (T.graphDist x o : ℝ)) ^ 8 := by
        have h1 : 1 ≤ (1 + (T.graphDist x o : ℝ)) ^ 8 :=
          one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (T.graphDist x o)])
        nlinarith [mul_le_mul_of_nonneg_left h1 hu.le]
      rcases hD' j x with ⟨hx, h⟩ | h
      · rw [h]
        exact (hD j ⟨x, hx⟩ v).trans (mul_le_mul_of_nonneg_right
          ((min_le_left u 1).trans hu') (norm_nonneg _))
      · rw [h]
        simp
        positivity
    exact (hj' k hk (extend p) hp D' hh).trans
      ((Finset.single_le_sum (f := a) (fun j hj => hnon j (by simpa using hj))
        (Finset.mem_range.mpr (by omega : k < r + 1))).trans ha)
  have h := rotation_series (restr q) B good hw hb hb0 hg hsm hbd
  have hsum : (fun z => ∑' i, f' i (rotateSpins B z (restr q))) =
      fun z => ∑' i, f i (rotateSpins A z q) := by
    funext z
    exact tsum_congr fun i => congrFun (hres i) z
  rw [hsum] at h
  refine ⟨h.1, fun k hk => (h.2.1 k hk).trans ?_, fun k hk => ?_⟩
  · exact tsum_congr fun i => by rw [hres i]
  · exact (h.2.2 k hk).congr fun i => by rw [hres i]

theorem sum_jets {J : Type} {f : J → Config G n → 𝕜} {b : J → ℝ}
    (hu : 0 < u) (hb : Summable b) (hb0 : ∀ i, 0 ≤ b i)
    (hl : ∀ i, DependsOn (f i) (T.sites E : Set G))
    (hs : ∀ i p, (∀ e ∈ E, ‖T.diff p e‖ < 4 * u) →
      ∀ k (A : Fin k → G → Skew n), ContDiffAt ℝ r (fun z => f i (rotateSpins A z p)) 0)
    (hj : ∀ i, T.JetLe r u o E (f i) (b i)) :
    T.JetLe r u o E (fun q => if ∀ e ∈ E, ‖T.diff q e‖ < 4 * u then
      -∑' i, f i q else 0) (∑' i, b i) := by
  classical
  by_cases hex : ∃ q : Config G n, ∀ e ∈ E, ‖T.diff q e‖ < 4 * u
  · obtain ⟨q₀, hq₀⟩ := hex
    choose d hd hder using hj
    have hnon := jet_coeff_nonneg hu q₀ hq₀ hder
    have hsum (j : ℕ) (hj : j ≤ r) : Summable (fun i => d i j) :=
      hb.of_nonneg_of_le (fun i => hnon i j hj) (fun i =>
        (Finset.single_le_sum (f := d i) (fun k hk => hnon i k (by simpa using hk))
          (Finset.mem_range.mpr (by omega : j < r + 1))).trans (hd i))
    refine ⟨fun j => ∑' i, d i j, ?_, ?_⟩
    · rw [← Summable.tsum_finsetSum (fun j hj => hsum j (by simpa using hj))]
      exact Summable.tsum_le_tsum hd
        (summable_sum (s := Finset.range (r + 1)) fun j hj => hsum j (by simpa using hj)) hb
    · intro j hj q hq A hA
      have h := local_rotation_series hu hb hb0 hl hs (fun i => ⟨d i, hd i, hder i⟩) q hq j A
      have he : (fun z => if ∀ e ∈ E, ‖T.diff (rotateSpins A z q) e‖ < 4 * u then
          -∑' i, f i (rotateSpins A z q) else 0) =ᶠ[𝓝 0]
          fun z => -∑' i, f i (rotateSpins A z q) := by
        filter_upwards [rotate_good hu q hq j A] with z hz
        rw [ite_eq_left hz]
      rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
      change ‖iteratedFDeriv ℝ j (-(fun z => ∑' i, f i (rotateSpins A z q))) 0
        (fun j => Pi.single j 1)‖ ≤ _
      rw [iteratedFDeriv_neg_apply, h.2.1 j hj, neg_apply, norm_neg]
      have hd' : Summable fun i =>
          ‖iteratedFDeriv ℝ j (fun z => f i (rotateSpins A z q)) 0
            (fun j => Pi.single j 1)‖ :=
        (hsum j hj).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hder i j hj q hq A hA)
      change ‖ContinuousMultilinearMap.apply ℝ _ 𝕜 (fun j => Pi.single j 1)
        (∑' i, iteratedFDeriv ℝ j (fun z => f i (rotateSpins A z q)) 0)‖ ≤ _
      rw [ContinuousLinearMap.map_tsum _ (h.2.2 j hj)]
      exact (norm_tsum_le_tsum_norm hd').trans
        (Summable.tsum_le_tsum (fun i => hder i j hj q hq A hA) hd' (hsum j hj))
  · refine ⟨fun _ => 0, by simpa using tsum_nonneg hb0, ?_⟩
    intro j hj q hq
    exact (hex ⟨q, hq⟩).elim

end SigmaModel.LogSmooth

