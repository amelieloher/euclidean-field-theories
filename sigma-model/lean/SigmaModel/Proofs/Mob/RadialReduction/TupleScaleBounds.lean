module

public import SigmaModel.Proofs.Mob.RadialReduction.TupleBounds
public import SigmaModel.Proofs.Mob.RadialReduction.Scales

/-! L5186 and L5227–L5236. Uniform budgets on the short logarithmic interval. -/

public section

namespace SigmaModel.MobRadialReduction

open scoped ENNReal NNReal

/-- Logarithmic radii of strengths within a factor four differ by at most 2^10,
once the smaller strength is at least four. -/
theorem radius_ratio {x y : ℝ} (hx : 1 ≤ x) (hy : 4 ≤ y) (hxy : x ≤ 4*y) :
    spinRadius 1 x ≤ 1024*spinRadius 1 y := by
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hl := Real.log_le_log hx0 hxy
  rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hy0.ne'] at hl
  have hl' : Real.log 4 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  have hh : Real.log x ≤ 2*Real.log y := by linarith
  have hpow : Real.log x^10 ≤ 1024*Real.log y^10 := by
    calc
      _ ≤ (2*Real.log y)^10 := pow_le_pow_left₀ (Real.log_nonneg hx) hh _
      _ = _ := by rw [mul_pow]; norm_num
  simp only [spinRadius,one_mul,Nat.ceil_natCast]
  apply Nat.ceil_le.mpr
  push_cast
  refine hpow.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))

/-- The short interval has common budgets for the crude field, derivative,
support count and exceptional event. -/
theorem tuple_bounds_of_strengths {n L d j : ℕ} [NeZero L]
    {φ : ℝ → ℝ} {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ} {p : ℝ≥0}
    {bₛ Cd acc T : ℝ} (hbₛ : 8 ≤ bₛ) (hCd : 0 ≤ Cd) (hacc : 0 ≤ acc) (hT : 0 ≤ T)
    {R : ℕ} (hR : 2*bₛ ≤ R)
    {levels : Finset ℕ} {periods : Set TuplePeriod}
    (hstrength : ∀ u ∈ levels, u < j ∧ bₛ/2 ≤ b u ∧ b u ≤ 2*bₛ ∧
      bₛ/2 ≤ b (u+1) ∧ b (u+1) ≤ 2*bₛ)
    (hpred : UniformPrediction n L φ b β p Cd acc d (24^d) levels periods)
    (hcard : ∀ u ∈ levels, ∀ a : ℕ, 1 ≤ a → a ≤ 24^d → ∀ o : Lattice,
      ((spinWindow o (6*spinRadius a (b u))).card:ℝ) ≤ b u)
    (hcompat : ∀ t ∈ periods, j ≤ t.k ∧
      t.X.IsCompatible (fun _ => ordinaryGrid φ L) t.k ∧
      (∀ u < t.k, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b u) ∧
      ∃ y : Lattice, t.cells = spinDescendants (L^(t.k-j)) y none)
    (hgap : ∀ t ∈ periods, 4*(R+1) ≤ L^(t.k-j))
    (htail : ∀ t ∈ periods, ∀ u ∈ levels, ∀ o : Lattice, ∀ a : ℕ, 1 ≤ a → a ≤ 24^d →
      ((t.X.spinJoint (n := n) (fun _ => ordinaryGrid φ L) b β u).map Prod.snd)
        {V | ¬spinGood (b (u+1)) 1 (spinRestrict (t.X.per (u+1))
          (spinWindow o (spinOutputRadius a (b (u+1)))) V)}^((p:ℝ)⁻¹) ≤
          ENNReal.ofReal T) :
    TupleTransportBounds n L d j φ b β Ag p (2*bₛ) (Cd*((d:ℝ)*(2*bₛ)))
      (Cd*(bₛ/2)^(-acc)*(1+(d:ℝ)*(2*bₛ))+2*T) (2*bₛ) Cd acc T R levels periods := by
  have hbₛ' : 0 < bₛ := by linarith
  refine ⟨by positivity,by positivity,by positivity,by positivity,hCd,hT,?_,hpred,?_,?_,?_,?_,
    hcompat,?_,htail⟩
  · intro u hu
    obtain ⟨huj,hlo,hhi,hlo',hhi'⟩ := hstrength u hu
    refine ⟨huj,by linarith,by linarith,hhi,radius_ratio (by linarith) (by linarith) ?_⟩
    linarith
  · intro u hu a ha haa o
    have hbig := hcard u hu a ha haa o
    have hsize : ((spinWindow o (spinRadius a (b u))).card:ℝ) ≤ b u := by
      refine le_trans ?_ hbig
      rw [lifted_window_card,lifted_window_card]
      gcongr
      omega
    have hbu : 0 < b u := by linarith [(hstrength u hu).2.1]
    rw [SpinPredictionBounds.noise_sq hbu]
    calc
      _ ≤ Cd*(b u)⁻¹*b u*((d:ℝ)*(2*bₛ)) := by gcongr
      _ = _ := by rw [mul_assoc Cd,inv_mul_cancel₀ hbu.ne',mul_one]
  · intro u hu
    have hb := Real.rpow_le_rpow_of_nonpos (show 0 < bₛ/2 by linarith)
      (hstrength u hu).2.1 (neg_nonpos.mpr hacc)
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hCd)
      (show 0 ≤ 1+(d:ℝ)*(2*bₛ) by positivity)) le_rfl
  · intro u hu a ha haa o
    exact (hcard u hu a ha haa o).trans (hstrength u hu).2.2.1
  · intro u hu a ha haa
    have hh := (hcard u hu a ha haa 0).trans ((hstrength u hu).2.2.1.trans hR)
    rw [lifted_window_card] at hh
    have hh' : (2*(6*spinRadius a (b u))+1)^2 ≤ R := by exact_mod_cast hh
    have hl : 6*spinRadius a (b u) ≤ (2*(6*spinRadius a (b u))+1) := by omega
    let m := 2*(6*spinRadius a (b u))+1
    have hpos : 1 ≤ m := by dsimp [m]; omega
    have hmul : m ≤ m*m := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left m hpos
    rw [← pow_two] at hmul
    exact hl.trans (hmul.trans hh')
  · intro t ht u hu
    have huj := (hstrength u hu).1.le
    have hjk := (hcompat t ht).1
    let D := L^(j-u)
    have hD : 1 ≤ D := by
      dsimp [D]
      have := pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (j-u)
      omega
    have hh : L^(t.k-u) = D*L^(t.k-j) := by
      dsimp [D]
      rw [← pow_add,show j-u+(t.k-j) = t.k-u by omega]
    rw [hh]
    calc
      _ ≤ 2*(D*(R+1)) := by
        change 2*(D+R) ≤ _
        apply Nat.mul_le_mul_left
        rw [Nat.mul_add,Nat.mul_one,add_comm D]
        have hmul : R ≤ D*R := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right R hD
        exact Nat.add_le_add_right hmul D
      _ < D*(4*(R+1)) := by nlinarith [Nat.mul_pos (by omega : 0 < D) (by omega : 0 < R+1)]
      _ ≤ _ := Nat.mul_le_mul_left D (hgap t ht)

/-- Insert the polynomial field and site budgets into the scalar averaged
energy bound. The constant is uniform in the strength and averaging depth. -/
theorem tuple_error_budget (M C₀ Cd : ℝ) (d : ℕ) (_hM : 2 < M)
    (hC₀ : 0 < C₀) (hCd : 0 ≤ Cd) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b N : ℝ), 8 ≤ b → 0 < N →
      let B := 2*b
      let U := Cd*((d:ℝ)*B)
      let E := Cd*(b/2)^(-M-20)*(1+(d:ℝ)*B)+2*(b/2)^(-M-20)
      C₀*(Real.sqrt ((d:ℝ)*U*((d:ℝ)*B))*((d:ℝ)*B) / N + (d:ℝ)*E) ≤
        C*(b^6/N+b^(-M-5)) := by
  let A := 4*(d:ℝ)^3*(Cd+1)
  let D := (d:ℝ)*(Cd*(1+2*(d:ℝ))+2)*2^(M+20)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C₀*(A+D),by positivity,?_⟩
  intro b N hb hN B U E
  have hb₁ : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hroot : Real.sqrt ((d:ℝ)*U*((d:ℝ)*B)) ≤ 2*(d:ℝ)^2*(Cd+1)*b := by
    by_cases hd : d = 0
    · simp [hd,U]
    · have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity)]
      dsimp [U,B]
      have h := mul_nonneg hCd (sub_nonneg.mpr hd₁)
      have h' := mul_nonneg hCd hCd
      have h'' : Cd ≤ (Cd+1)^2*(d:ℝ) := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left h'' (show 0 ≤ 4*(d:ℝ)^3*b^2 by positivity)]
  have hfield : Real.sqrt ((d:ℝ)*U*((d:ℝ)*B))*((d:ℝ)*B) ≤ A*b^6 := by
    calc
      _ ≤ (2*(d:ℝ)^2*(Cd+1)*b)*((d:ℝ)*B) := mul_le_mul_of_nonneg_right hroot (by positivity)
      _ = A*b^2 := by dsimp [A,B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb₁ (by decide)) hA
  have hpow : (b/2)^(-M-20) = 2^(M+20)*b^(-M-20) := by
    rw [Real.div_rpow hb0.le (by norm_num),div_eq_mul_inv,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    rw [show -(-M-20) = M+20 by ring,mul_comm]
  have htail : (d:ℝ)*E ≤ D*b^(-M-5) := by
    dsimp only [E,B,D]
    rw [hpow]
    have hbpow : b*b^(-M-20) ≤ b^(-M-5) := by
      calc
        _ = b^(1:ℝ)*b^(-M-20) := by rw [Real.rpow_one]
        _ = b^(1+(-M-20)) := (Real.rpow_add hb0 _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hb₁ (by linarith)
    have hfac : 1+2*(d:ℝ)*b ≤ (1+2*(d:ℝ))*b := by nlinarith
    calc
      _ ≤ (d:ℝ)*(Cd*((1+2*(d:ℝ))*b)+2*b)*(2^(M+20)*b^(-M-20)) := by
        have h₂ : (2:ℝ) ≤ 2*b := by linarith
        have hh := mul_le_mul_of_nonneg_left hfac hCd
        have hh' := mul_le_mul_of_nonneg_right (add_le_add hh h₂)
          (by positivity : 0 ≤ 2^(M+20)*b^(-M-20))
        nlinarith [mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (α := ℝ) d)]
      _ = D*(b*b^(-M-20)) := by dsimp [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbpow hD
  calc
    _ ≤ C₀*(A*b^6/N+D*b^(-M-5)) := by gcongr
    _ ≤ _ := by
      have h₁ : 0 ≤ D*(b^6/N) := by positivity
      have h₂ : 0 ≤ A*b^(-M-5) := by positivity
      rw [mul_assoc C₀]
      apply mul_le_mul_of_nonneg_left _ hC₀.le
      calc
        A*b^6/N + D*b^(-M-5) =
          A*(b^6/N)+D*b^(-M-5) := by ring
        _ ≤ A*(b^6/N)+D*b^(-M-5)+(D*(b^6/N)+A*b^(-M-5)) :=
          le_add_of_nonneg_right (add_nonneg h₁ h₂)
        _ = _ := by ring

end SigmaModel.MobRadialReduction
