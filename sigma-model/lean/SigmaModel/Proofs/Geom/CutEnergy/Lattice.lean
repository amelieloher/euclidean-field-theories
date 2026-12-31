module

public import SigmaModel.Proofs.Geom.CutEnergy.Grid
public import SigmaModel.Proofs.Geom.CutEnergy.Chords
public import SigmaModel.Proofs.Geom.Profile.Family
public import SigmaModel.Proofs.Geom.HalfInteger.Energy

/-! InsertionCutLatticeEnergy, P2:L3976 and L3997. -/

public section

namespace SigmaModel

namespace CutEnergy

private theorem face_norm (z : ℤ × ℤ) : 1 / 2 ≤ ‖faceSite z‖ := by
  have h : (1 / 2 : ℝ) ≤ |(z.1 : ℝ) + 1 / 2| := by
    rcases le_or_gt z.1 (-1) with h | h
    · have h' : (z.1 : ℝ) ≤ -1 := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h' : (0 : ℤ) ≤ z.1 := by omega
      have h'' : (0 : ℝ) ≤ z.1 := by exact_mod_cast h'
      rw [abs_of_nonneg (by linarith)]
      linarith
  exact h.trans (PiLp.norm_apply_le (faceSite z) 0)

private theorem face_step₀ (z : ℤ × ℤ) :
    ‖faceSite z - faceSite (z.1 + 1, z.2)‖ = 1 := by
  have h : faceSite z - faceSite (z.1 + 1, z.2) = EuclideanSpace.single 0 (-1) := by
    ext i
    fin_cases i <;> simp [faceSite]
  rw [h, PiLp.norm_single]
  norm_num

private theorem face_step₁ (z : ℤ × ℤ) :
    ‖faceSite z - faceSite (z.1, z.2 + 1)‖ = 1 := by
  have h : faceSite z - faceSite (z.1, z.2 + 1) = EuclideanSpace.single 1 (-1) := by
    ext i
    fin_cases i <;> simp [faceSite]
  rw [h, PiLp.norm_single]
  norm_num

private theorem face_cover {R : ℝ} (hR : 0 ≤ R) :
    ∃ S : Finset (ℤ × ℤ), (S.card : ℝ) ≤ (2 * R + 3)^2 ∧
      ∀ z, ‖faceSite z‖ ≤ R → z ∈ S := by
  let e : Bg.Lattice ≃ ℤ × ℤ := finTwoArrowEquiv ℤ
  let a : E2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
  obtain ⟨S, hS, hc⟩ := grid_cover a hR
  refine ⟨S.map e.toEmbedding, by simpa using hS, ?_⟩
  intro z hz
  apply Finset.mem_map.mpr
  refine ⟨e.symm z, hc _ ?_, e.apply_symm_apply z⟩
  have he : a + WithLp.toLp 2 (fun i => ((e.symm z) i : ℝ)) = faceSite z := by
    ext i
    fin_cases i <;> simp [a, e, finTwoArrowEquiv, piFinTwoEquiv, faceSite] <;> ring
  simpa only [he] using hz

private theorem cutoff_inside (ψ : ℝ → ℝ) (hψ : InsertionCutoff ψ) {R t : ℝ}
    (hR : 0 < R) (x : E2) (hx : ‖x‖ ≤ R) :
    insertionProfile ψ R t (ContinuousLinearEquiv.refl ℝ E2) x =
      insertionProfile (fun _ => 1) 1 t (ContinuousLinearEquiv.refl ℝ E2) x := by
  rw [profile_amplitude ψ R t x, hψ.2.2.1 _ ((div_le_one hR).2 hx), mul_one]

private theorem cutoff_outside (ψ : ℝ → ℝ) (hψ : InsertionCutoff ψ) {R t : ℝ}
    (hR : 0 < R) (x : E2) (hx : 2 * R ≤ ‖x‖) :
    insertionProfile ψ R t (ContinuousLinearEquiv.refl ℝ E2) x =
      EuclideanSpace.single 2 1 := by
  have hz : ψ (‖x‖ / R) = 0 := hψ.2.2.2 _ ((le_div_iff₀ hR).2 hx)
  have hn : ‖x‖ ≠ 0 := by linarith
  ext i
  fin_cases i <;> simp [insertionProfile, hz, hn]

private theorem bond_bound (ψ : ℝ → ℝ) (hψ : InsertionCutoff ψ)
    (K R t : ℝ) (hR : 1 ≤ R)
    (hc : ∀ x y : E2, ‖x - y‖ ≤ 1 → 1 / 2 ≤ ‖x‖ → 1 / 2 ≤ ‖y‖ →
      (R < ‖x‖ ∨ R < ‖y‖) → (‖x‖ ≤ 2 * R ∨ ‖y‖ ≤ 2 * R) →
      ‖insertionProfile ψ R t (ContinuousLinearEquiv.refl ℝ E2) x -
        insertionProfile ψ R t (ContinuousLinearEquiv.refl ℝ E2) y‖ ≤ K * t / R^2)
    (x y : E2) (hd : ‖x - y‖ ≤ 1) (hx : 1 / 2 ≤ ‖x‖) (hy : 1 / 2 ≤ ‖y‖) :
    let q := insertionProfile ψ R t (ContinuousLinearEquiv.refl ℝ E2)
    let u := insertionProfile (fun _ => 1) 1 t (ContinuousLinearEquiv.refl ℝ E2)
    ‖q x - q y‖ ^ 2 ≤ ‖u x - u y‖ ^ 2 + (K * t / R^2)^2 := by
  intro q u
  have hRpos : 0 < R := by linarith
  by_cases hin : ‖x‖ ≤ R ∧ ‖y‖ ≤ R
  · rw [show q x = u x from cutoff_inside ψ hψ hRpos x hin.1,
      show q y = u y from cutoff_inside ψ hψ hRpos y hin.2]
    linarith [sq_nonneg (K * t / R^2)]
  by_cases hout : 2 * R ≤ ‖x‖ ∧ 2 * R ≤ ‖y‖
  · rw [show q x = _ from cutoff_outside ψ hψ hRpos x hout.1,
      show q y = _ from cutoff_outside ψ hψ hRpos y hout.2, sub_self, norm_zero]
    nlinarith [sq_nonneg ‖u x - u y‖, sq_nonneg (K * t / R^2)]
  have h1 : R < ‖x‖ ∨ R < ‖y‖ := by
    by_cases h : R < ‖x‖
    · exact Or.inl h
    · exact Or.inr (lt_of_not_ge fun hy => hin ⟨le_of_not_gt h, hy⟩)
  have h2 : ‖x‖ ≤ 2 * R ∨ ‖y‖ ≤ 2 * R := by
    by_cases h : ‖x‖ ≤ 2 * R
    · exact Or.inl h
    · exact Or.inr (le_of_lt (lt_of_not_ge fun hy => hout ⟨(lt_of_not_ge h).le, hy⟩))
  have h := pow_le_pow_left₀ (norm_nonneg _) (hc x y hd hx hy h1 h2) 2
  linarith [sq_nonneg ‖u x - u y‖]

private theorem site_speed (ψ : ℝ → ℝ) (hψ : InsertionCutoff ψ) {R : ℝ} (hR : 0 < R)
    (x : E2) (hx : 1 / 2 ≤ ‖x‖) (t : ℝ) :
    ‖insertionProfile ψ R t (ContinuousLinearEquiv.refl ℝ E2) x‖ = 1 ∧
      DifferentiableAt ℝ (fun u => insertionProfile ψ R u
        (ContinuousLinearEquiv.refl ℝ E2) x) t ∧
      ‖deriv (fun u => insertionProfile ψ R u (ContinuousLinearEquiv.refl ℝ E2) x) t‖ ≤ 4 := by
  let A := ContinuousLinearEquiv.refl ℝ E2
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx; linarith
  obtain ⟨hs, hp⟩ := InsertionProfileFamily.proof ψ hψ Set.univ isOpen_univ
    (fun _ => R) id (fun _ => A) contDiff_const.contDiffOn contDiff_id.contDiffOn
    contDiff_const.contDiffOn (fun _ _ => hR)
  refine ⟨(hp t (Set.mem_univ t) x).1 (Or.inr hx0), ?_, ?_⟩
  · have hcomp : ContDiffOn ℝ 1 (fun u : ℝ => insertionProfile ψ R u A x) Set.univ :=
      (hs.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ _ => ⟨Set.mem_univ _, Or.inr hx0⟩)
    exact (contDiffOn_univ.mp hcomp).differentiable (by norm_num) t
  · apply norm_deriv_le_of_lip' (by norm_num : (0 : ℝ) ≤ 4)
    apply Filter.Eventually.of_forall
    intro u
    rw [profile_amplitude ψ R u x, profile_amplitude ψ R t x]
    refine (varying_chord_le _ _ x x hx0 hx0).trans ?_
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← sub_mul, abs_mul,
      abs_of_nonneg (hψ.2.1 _).1, Real.norm_eq_abs]
    have hr : 0 < ‖x‖ := by linarith
    apply (div_le_iff₀ (mul_pos hr hr)).2
    have hcut := (hψ.2.1 (‖x‖ / R)).2
    have h1 : |u - t| * ψ (‖x‖ / R) ≤ |u - t| * 1 :=
      mul_le_mul_of_nonneg_left hcut (abs_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg x)
    have h3 : 2 * |u - t| * ‖x‖ ≤ 4 * |u - t| * (‖x‖ * ‖x‖) := by
      have h := mul_nonneg (show 0 ≤ 4 * ‖x‖ - 2 by linarith)
        (mul_nonneg (abs_nonneg (u - t)) (norm_nonneg x))
      nlinarith
    linarith

end CutEnergy

open CutEnergy

theorem InsertionCutLatticeEnergy.proof : InsertionCutLatticeEnergy.Stmt := by
  have huncut := InsertionUncutLatticeEnergy.proof
  intro ψ hψ
  obtain ⟨K, hK, hc⟩ := cutoff_chord ψ hψ
  refine ⟨81 * K^2, by positivity, ?_⟩
  intro D s hD hs
  let R := D * s
  have hR : 1 ≤ R := by dsimp [R]; nlinarith
  have hRp : 0 < R := by linarith
  obtain ⟨S, hS, hcover⟩ := face_cover (show 0 ≤ 2 * R + 1 by positivity)
  have hcard : (S.card : ℝ) ≤ 81 * R^2 := by
    refine hS.trans ?_
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (2 * R + 1) + 3)
      (show 2 * (2 * R + 1) + 3 ≤ 9 * R by linarith) 2
    nlinarith
  refine ⟨4, by norm_num, ?_⟩
  intro t ht hts q e
  refine ⟨fun x => site_speed ψ hψ hRp (faceSite x) (face_norm x) t, ?_⟩
  let u := insertionProfile (fun _ => 1) 1 t (ContinuousLinearEquiv.refl ℝ E2)
  let b (x : ℤ × ℤ) := (‖u (faceSite x) - u (faceSite (x.1 + 1, x.2))‖^2 +
    ‖u (faceSite x) - u (faceSite (x.1, x.2 + 1))‖^2) / 2
  obtain ⟨hb, hb'⟩ := huncut t ht
  have hbs : Summable b := hb
  have hbE : (∑' x, b x) ≤ 4 * Real.pi := hb'
  have hzero (x : ℤ × ℤ) (hx : x ∉ S) : e x = 0 := by
    have hn : 2 * R + 1 < ‖faceSite x‖ := lt_of_not_ge fun h => hx (hcover x h)
    have h1 := abs_le.mp (abs_norm_sub_norm_le (faceSite x) (faceSite (x.1 + 1, x.2)))
    have h2 := abs_le.mp (abs_norm_sub_norm_le (faceSite x) (faceSite (x.1, x.2 + 1)))
    rw [face_step₀] at h1
    rw [face_step₁] at h2
    have ho (z : ℤ × ℤ) (hz : 2 * R ≤ ‖faceSite z‖) :
        q (faceSite z) = EuclideanSpace.single 2 1 := cutoff_outside ψ hψ hRp _ hz
    simp only [e, ho x (by linarith), ho (x.1 + 1, x.2) (by linarith [h1.2]),
      ho (x.1, x.2 + 1) (by linarith [h2.2]), sub_self, norm_zero]
    norm_num
  have he : Summable e := summable_of_ne_finset_zero hzero
  refine ⟨he, ?_⟩
  have hlocal (x : ℤ × ℤ) : e x ≤ b x + (K * t / R^2)^2 := by
    have h0 := bond_bound ψ hψ K R t hR (hc R t hR ht)
      (faceSite x) (faceSite (x.1 + 1, x.2)) (face_step₀ x).le
      (face_norm x) (face_norm _)
    have h1 := bond_bound ψ hψ K R t hR (hc R t hR ht)
      (faceSite x) (faceSite (x.1, x.2 + 1)) (face_step₁ x).le
      (face_norm x) (face_norm _)
    dsimp only [R] at h0 h1
    dsimp only [e, b, q, u, R]
    linarith only [h0, h1]
  have hcE : (S.card : ℝ) * (K * t / R^2)^2 ≤ 81 * K^2 / D^2 := by
    calc
      _ ≤ (81 * R^2) * (K * t / R^2)^2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = 81 * K^2 * t^2 / R^2 := by field_simp
      _ ≤ 81 * K^2 * s^2 / R^2 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hts 2) (by positivity))
          (by positivity)
      _ = _ := by dsimp [R]; field_simp
  rw [tsum_eq_sum hzero]
  calc
    ∑ x ∈ S, e x ≤ ∑ x ∈ S, (b x + (K * t / R^2)^2) :=
      Finset.sum_le_sum fun x _ => hlocal x
    _ = ∑ x ∈ S, b x + (S.card : ℝ) * (K * t / R^2)^2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∑' x, b x) + 81 * K^2 / D^2 :=
      add_le_add (hbs.sum_le_tsum S (fun x _ => by dsimp [b]; positivity)) hcE
    _ ≤ _ := by linarith

end SigmaModel


