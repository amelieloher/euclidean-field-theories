module

public import SigmaModel.Proofs.Mob.TrialGradient.Profile
public import SigmaModel.Proofs.Mob.TrialGradient.Matrix

/-! Profile products and the coordinate rotation comparison at L5553–L5557. -/

public section

open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace SigmaModel.MobTrialPairing

open MobTrialGradientProof CostTuples

noncomputable section

theorem profile_pair_bounds {R s d : ℕ} (a : Site R R) (hs : 0 < s) (hd : 0 < d)
    (hR : s*d ≤ R) {r C ε : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hside : (s-1 : ℕ)/r ≤ ε) (b c : Site R R → ℂ)
    (hb : MobProfileBound (square a (s*d)) r C (s*d : ℕ) b)
    (hc : MobProfileBound (square a (s*d)) r C (s*d : ℕ) c) :
    let w := fun o : MobOffset d => ((s : ℂ)^2) *
      conj (mobProfileMean b (cellCorner (s := s) a o) s) *
      mobProfileMean c (cellCorner (s := s) a o) s
    (∀ o, ‖w o‖ ≤ (Fintype.card (MobOffset d) : ℝ)⁻¹*C^2) ∧
    ‖(∑ o, w o) - ∑ x ∈ square a (s*d), conj (b x) * c x‖ ≤ 8*C^2*ε := by
  classical
  dsimp only
  let S : ℝ := (s*d : ℕ)
  let K := C/S
  let M := C/(S*r)
  have hS : 0 < S := by dsimp [S]; positivity
  have hK : 0 ≤ K := by positivity
  have hM : 0 ≤ M := by positivity
  have hsub (o : MobOffset d) := (child_squares hR hs a).1 o |>.1
  have hbound (f : Site R R → ℂ)
      (hf : MobProfileBound (square a (s*d)) r C (s*d : ℕ) f) (o : MobOffset d) :
      ‖mobProfileMean f (cellCorner (s := s) a o) s‖ ≤ K ∧
      ∀ x ∈ square (cellCorner (s := s) a o) s,
        ‖f x‖ ≤ K ∧ ‖f x - mobProfileMean f (cellCorner (s := s) a o) s‖ ≤
          4*(s-1 : ℕ)*M := by
    have hv (x : Site R R) (hx : x ∈ square (cellCorner (s := s) a o) s) :
        ‖f x‖ ≤ K := (le_div_iff₀ hS).2 (by rw [mul_comm]; exact hf.1 x (hsub o hx))
    have he (x : Site R R) (hx : x ∈ square (cellCorner (s := s) a o) s)
        (i : Fin 2) (hi : x + step R R i ∈ square (cellCorner (s := s) a o) s) :
        ‖f (x + step R R i) - f x‖ ≤ M :=
      (le_div_iff₀ (mul_pos hS hr)).2 (by rw [mul_comm]; exact hf.2 x (hsub o hx) i (hsub o hi))
    exact ⟨profile_mean_norm_le _ f hs hK hv, fun x hx =>
      ⟨hv x hx, mean_oscillation _ f hs hM he x hx⟩⟩
  let u := fun o : MobOffset d => mobProfileMean b (cellCorner (s := s) a o) s
  let v := fun o : MobOffset d => mobProfileMean c (cellCorner (s := s) a o) s
  let w := fun o : MobOffset d => (s : ℂ)^2 * conj (u o) * v o
  have hprod (o : MobOffset d) : ‖w o‖ ≤ (s : ℝ)^2*K^2 := by
    simp only [w, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_conj]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hbound b hb o).1 (by positivity))
      (hbound c hc o).1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine ⟨fun o => (hprod o).trans_eq ?_, ?_⟩
  · simp only [K, S, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    field_simp
  · change ‖(∑ o, w o) - ∑ x ∈ square a (s*d), conj (b x) * c x‖ ≤ _
    rw [cell_sum a hs hd hR, ← Finset.sum_sub_distrib]
    have hterm (o : MobOffset d) : ‖w o -
        ∑ x : MobOffset s, conj (b (mobSite (cellCorner (s := s) a o) x)) *
          c (mobSite (cellCorner (s := s) a o) x)‖ ≤ (s : ℝ)^2*(8*K*(s-1 : ℕ)*M) := by
      have heq : w o = ∑ _ : MobOffset s, conj (u o)*v o := by
        simp [w, Fintype.card_prod, ← pow_two, mul_assoc]
      rw [heq, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hh (x : MobOffset s) :
          ‖conj (u o)*v o - conj (b (mobSite (cellCorner (s := s) a o) x)) *
            c (mobSite (cellCorner (s := s) a o) x)‖ ≤ 8*K*(s-1 : ℕ)*M := by
        let z := mobSite (cellCorner (s := s) a o) x
        have hz : z ∈ square (cellCorner (s := s) a o) s :=
          mem_square_coords.mpr ⟨_, x.1.isLt, _, x.2.isLt, rfl⟩
        change ‖conj (u o)*v o - conj (b z)*c z‖ ≤ _
        rw [show conj (u o)*v o - conj (b z)*c z =
            conj (u o) * (v o - c z) + conj (u o - b z)*c z by rw [map_sub]; ring]
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, Complex.norm_conj]
        rw [norm_sub_rev (v o), norm_sub_rev (u o)]
        have h1 := mul_le_mul (hbound b hb o).1 ((hbound c hc o).2 z hz).2
          (norm_nonneg _) hK
        have h2 := mul_le_mul ((hbound b hb o).2 z hz).2 ((hbound c hc o).2 z hz).1
          (norm_nonneg _) (by positivity)
        exact (add_le_add h1 h2).trans_eq (by ring)
      calc
        _ ≤ ∑ _ : MobOffset s, 8*K*(s-1 : ℕ)*M := Finset.sum_le_sum fun x _ => hh x
        _ = _ := by simp [Fintype.card_prod, ← pow_two]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun o _ => hterm o).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, K, M, S]
    calc
      _ = 8*C^2*((s-1 : ℕ)/r) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hside (by positivity)

/-- Formula for the first component of the coordinate rotation. -/
theorem rotation_first_apply {n : ℕ} (hn : 0 < n) (e z : Amb n) :
    firstCoord (Matrix.toEuclideanLin (mobTrialRotation e) z) =
      inner ℝ e z - e ⟨0,hn⟩ * z ⟨0,hn⟩ := by
  let i : Fin n := ⟨0,hn⟩
  let w : Amb n := EuclideanSpace.single i 1
  have hw : (WithLp.toLp 2 (fun j : Fin n => if j.val = 0 then (1:ℝ) else 0)) = w := by
    apply PiLp.ext
    intro j
    by_cases hj : j = i
    · subst j
      simp [w,i]
    · have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [w, hj, hj']
  have hdot (u v : Amb n) : (u : Fin n → ℝ) ⬝ᵥ (v : Fin n → ℝ) = inner ℝ u v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  unfold mobTrialRotation
  rw [hw]
  change firstCoord (WithLp.toLp 2 ((Matrix.vecMulVec w e - Matrix.vecMulVec e w).mulVec
    z.ofLp)) = _
  rw [Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, hdot, hdot,
    op_smul_eq_smul, op_smul_eq_smul, WithLp.toLp_sub, WithLp.toLp_smul, WithLp.toLp_smul]
  simp [firstCoord, hn, w, i, EuclideanSpace.inner_single_left]
  ring

/-- The first component of the trial rotation is a linear functional with
norm at most two when its exterior direction has norm at most one. -/
theorem rotation_first_sub {n : ℕ} (hn : 0 < n) (e u v : Amb n) (he : ‖e‖ ≤ 1) :
    |firstCoord (Matrix.toEuclideanLin (mobTrialRotation e) u) -
      firstCoord (Matrix.toEuclideanLin (mobTrialRotation e) v)| ≤ 2*‖u-v‖ := by
  let i : Fin n := ⟨0,hn⟩
  have hfirst (z : Amb n) := rotation_first_apply hn e z
  rw [hfirst, hfirst, show (inner ℝ e u - e i * u i) - (inner ℝ e v - e i * v i) =
    inner ℝ e (u-v) - e i * (u-v) i by rw [inner_sub_right]; simp; ring]
  have hi : |e i| ≤ 1 := (show |e i| ≤ ‖e‖ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le e i).trans he
  have hdiff : |(u-v) i| ≤ ‖u-v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u-v) i
  calc
    _ ≤ |inner ℝ e (u-v)| + |e i * (u-v) i| := abs_sub _ _
    _ ≤ ‖e‖ * ‖u-v‖ + |e i| * |(u-v) i| := by rw [abs_mul]; gcongr; exact abs_real_inner_le_norm _ _
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right he (norm_nonneg (u-v)),
      mul_le_mul hi hdiff (abs_nonneg _) zero_le_one]

theorem rotation_first_self {n : ℕ} (hn : 0 < n) (e : Amb n) (he : ‖e‖ = 1) :
    firstCoord (Matrix.toEuclideanLin (mobTrialRotation e) e) =
      ‖Matrix.toEuclideanLin (mobTrialRotation e) e‖^2 := by
  rw [rotation_sq hn e he, projection_diag, rotation_first_apply hn,
    real_inner_self_eq_norm_sq, he]
  ring

end

end SigmaModel.MobTrialPairing

