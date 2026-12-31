module

public import YMFlow.M3.Proofs.Reduction.Kn

/-!
# l.reduction, helper: products of lines

`mm f g` converges absolutely and is of polynomial growth, or decays faster than every power, when one factor decays
faster than every power (`DecL`) and the other grows polynomially or decays.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {α β γ : Type} {pa : α → Dir → ℝ} {pb : β → Dir → ℝ} {pc : γ → Dir → ℝ}

theorem DecL.gg {L : α → β → Lib.Ward.T3} (h : Lib.Ward.DecL pa pb L) :
    Lib.Ward.GG (fun a => 1 + enorm4 (pa a)) (fun b => 1 + enorm4 (pb b)) L := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨C, hC, hk⟩ := hm 0
  refine ⟨m, C, hC, fun a b => ?_⟩
  have := hk a b
  rw [pow_zero, mul_one] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact le_mul_of_one_le_right (pow_nonneg (Lib.Ward.wt_nn _) _) (one_le_pow₀ (Lib.Ward.wt_one _))

theorem mm_dec_dec (hb : Lib.Ward.IsWt fun b => 1 + enorm4 (pb b)) {f : α → β → Lib.Ward.T3} {g : β → γ → Lib.Ward.T3} (hf : Lib.Ward.DecL pa pb f)
    (hg : Lib.Ward.DecL pb pc g) : (∀ a c, Summable fun b => Lib.Ward.n3 (f a b) * Lib.Ward.n3 (g b c)) ∧ Lib.Ward.DecL pa pc (Lib.Ward.mm f g) := by
  obtain ⟨mf, hmf⟩ := hf
  obtain ⟨mg, hmg⟩ := hg
  have key : ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a b c, Lib.Ward.n3 (f a b) * Lib.Ward.n3 (g b c) * Lib.Ward.dd (pa a) (pc c) ^ K * (1 + enorm4 (pb b)) ^ 6 ≤
      C * (1 + enorm4 (pa a)) ^ (mf + mg + 6) := fun K => by
    obtain ⟨Cg, hCg, kg⟩ := hmg K
    obtain ⟨Cf, hCf, kf⟩ := hmf (K + mg + 6)
    refine ⟨Cf * Cg, mul_nonneg hCf hCg, fun a b c => ?_⟩
    have d1 := Lib.Ward.one_le_dd (pa a) (pb b)
    have wa := Lib.Ward.wt_nn (pa a)
    have wb := Lib.Ward.wt_nn (pb b)
    have nf := Lib.Ward.n3_nonneg (f a b)
    have ng := Lib.Ward.n3_nonneg (g b c)
    have hw : 1 + enorm4 (pb b) ≤ (1 + enorm4 (pa a)) * Lib.Ward.dd (pa a) (pb b) := Lib.Ward.w_le_dd _ _
    have tri : Lib.Ward.dd (pa a) (pc c) ^ K ≤ Lib.Ward.dd (pa a) (pb b) ^ K * Lib.Ward.dd (pb b) (pc c) ^ K := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (zero_le_one.trans (Lib.Ward.one_le_dd _ _)) (Lib.Ward.dd_tri _ _ _) K
    have dd0 : 0 ≤ Lib.Ward.dd (pa a) (pb b) := by linarith
    calc Lib.Ward.n3 (f a b) * Lib.Ward.n3 (g b c) * Lib.Ward.dd (pa a) (pc c) ^ K * (1 + enorm4 (pb b)) ^ 6
        ≤ Lib.Ward.n3 (f a b) * Lib.Ward.n3 (g b c) * (Lib.Ward.dd (pa a) (pb b) ^ K * Lib.Ward.dd (pb b) (pc c) ^ K) * (1 + enorm4 (pb b)) ^ 6 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tri (mul_nonneg nf ng)) (pow_nonneg wb 6)
      _ = Lib.Ward.n3 (f a b) * Lib.Ward.dd (pa a) (pb b) ^ K * (Lib.Ward.n3 (g b c) * Lib.Ward.dd (pb b) (pc c) ^ K) * (1 + enorm4 (pb b)) ^ 6 := by
          ring
      _ ≤ Lib.Ward.n3 (f a b) * Lib.Ward.dd (pa a) (pb b) ^ K * (Cg * (1 + enorm4 (pb b)) ^ mg) * (1 + enorm4 (pb b)) ^ 6 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (kg b c) (mul_nonneg nf (pow_nonneg dd0 _)))
            (pow_nonneg wb 6)
      _ = Cg * (Lib.Ward.n3 (f a b) * Lib.Ward.dd (pa a) (pb b) ^ K * (1 + enorm4 (pb b)) ^ (mg + 6)) := by ring
      _ ≤ Cg * (Lib.Ward.n3 (f a b) * Lib.Ward.dd (pa a) (pb b) ^ K * ((1 + enorm4 (pa a)) * Lib.Ward.dd (pa a) (pb b)) ^ (mg + 6)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ wb hw _)
            (mul_nonneg nf (pow_nonneg dd0 _))) hCg
      _ = Cg * (1 + enorm4 (pa a)) ^ (mg + 6) * (Lib.Ward.n3 (f a b) * Lib.Ward.dd (pa a) (pb b) ^ (K + mg + 6)) := by
          rw [mul_pow]; ring
      _ ≤ Cg * (1 + enorm4 (pa a)) ^ (mg + 6) * (Cf * (1 + enorm4 (pa a)) ^ mf) :=
          mul_le_mul_of_nonneg_left (kf a b) (mul_nonneg hCg (pow_nonneg wa _))
      _ = _ := by ring
  refine ⟨fun a c => ?_, mf + mg + 6, fun K => ?_⟩
  · obtain ⟨C, hC, hk⟩ := key 0
    exact (hb.summable_of (fun b => mul_nonneg (Lib.Ward.n3_nonneg _) (Lib.Ward.n3_nonneg _))
      (C := C * (1 + enorm4 (pa a)) ^ (mf + mg + 6)) fun b => by simpa only [pow_zero, mul_one] using hk a b c).1
  · obtain ⟨C, hC, hk⟩ := key K
    refine ⟨C * Lib.Ward.IsWt.Z (fun b => 1 + enorm4 (pb b)), mul_nonneg hC hb.Z_nonneg, fun a c => ?_⟩
    have hs := hb.sm_of (f := fun b => Lib.Ward.dd (pa a) (pc c) ^ K • (f a b * g b c))
      (C := C * (1 + enorm4 (pa a)) ^ (mf + mg + 6)) fun b => by
        rw [Lib.Ward.n3_smul, abs_of_nonneg (pow_nonneg (zero_le_one.trans (Lib.Ward.one_le_dd _ _)) _)]
        have := hk a b c
        have e1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Lib.Ward.n3_mul_le (f a b) (g b c))
          (pow_nonneg (zero_le_one.trans (Lib.Ward.one_le_dd (pa a) (pc c))) K)) (pow_nonneg (Lib.Ward.wt_nn (pb b)) 6)
        linarith [mul_comm (Lib.Ward.n3 (f a b * g b c)) (Lib.Ward.dd (pa a) (pc c) ^ K)]
    have e : Lib.Ward.n3 (Lib.Ward.mm f g a c) * Lib.Ward.dd (pa a) (pc c) ^ K = Lib.Ward.n3 (∑' b, Lib.Ward.dd (pa a) (pc c) ^ K • (f a b * g b c)) := by
      rw [tsum_const_smul'' (Lib.Ward.dd (pa a) (pc c) ^ K), Lib.Ward.n3_smul,
        abs_of_nonneg (pow_nonneg (zero_le_one.trans (Lib.Ward.one_le_dd _ _)) _), mul_comm]
      rfl
    rw [e]
    calc _ ≤ C * (1 + enorm4 (pa a)) ^ (mf + mg + 6) * Lib.Ward.IsWt.Z fun b => 1 + enorm4 (pb b) := hs.2
      _ = _ := by ring

/-- A line decaying from its first label times a line of polynomial growth. -/
theorem mm_dec_gg (hb : Lib.Ward.IsWt fun b => 1 + enorm4 (pb b)) {f : α → β → Lib.Ward.T3} {g : β → γ → Lib.Ward.T3} (hf : Lib.Ward.DecL pa pb f)
    (hg : Lib.Ward.GG (fun b => 1 + enorm4 (pb b)) (fun c => 1 + enorm4 (pc c)) g) :
    (∀ a c, Summable fun b => Lib.Ward.n3 (f a b) * Lib.Ward.n3 (g b c)) ∧
      Lib.Ward.GG (fun a => 1 + enorm4 (pa a)) (fun c => 1 + enorm4 (pc c)) (Lib.Ward.mm f g) := by
  obtain ⟨K, C, hC, hk⟩ := hg
  obtain ⟨mf, hmf⟩ := hf
  obtain ⟨Cf, hCf, kf⟩ := hmf (K + 6)
  have key : ∀ a b c, Lib.Ward.n3 (f a b) * Lib.Ward.n3 (g b c) * (1 + enorm4 (pb b)) ^ 6 ≤
      C * Cf * ((1 + enorm4 (pa a)) ^ (K + 6 + mf) * (1 + enorm4 (pc c)) ^ K) := fun a b c => by
    have wa := Lib.Ward.wt_nn (pa a)
    have wb := Lib.Ward.wt_nn (pb b)
    have wc := Lib.Ward.wt_nn (pc c)
    have hw : 1 + enorm4 (pb b) ≤ (1 + enorm4 (pa a)) * Lib.Ward.dd (pa a) (pb b) := Lib.Ward.w_le_dd _ _
    calc Lib.Ward.n3 (f a b) * Lib.Ward.n3 (g b c) * (1 + enorm4 (pb b)) ^ 6 ≤ Lib.Ward.n3 (f a b) * (C * ((1 + enorm4 (pb b)) ^ K * (1 + enorm4 (pc c)) ^ K)) * (1 + enorm4 (pb b)) ^ 6 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hk b c) (Lib.Ward.n3_nonneg _)) (pow_nonneg wb 6)
      _ = C * (1 + enorm4 (pc c)) ^ K * (Lib.Ward.n3 (f a b) * (1 + enorm4 (pb b)) ^ (K + 6)) := by ring
      _ ≤ C * (1 + enorm4 (pc c)) ^ K * (Lib.Ward.n3 (f a b) * ((1 + enorm4 (pa a)) * Lib.Ward.dd (pa a) (pb b)) ^ (K + 6)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ wb hw _) (Lib.Ward.n3_nonneg _))
            (mul_nonneg hC (pow_nonneg wc _))
      _ = C * (1 + enorm4 (pc c)) ^ K * (1 + enorm4 (pa a)) ^ (K + 6) * (Lib.Ward.n3 (f a b) * Lib.Ward.dd (pa a) (pb b) ^ (K + 6)) := by
          rw [mul_pow]; ring
      _ ≤ C * (1 + enorm4 (pc c)) ^ K * (1 + enorm4 (pa a)) ^ (K + 6) * (Cf * (1 + enorm4 (pa a)) ^ mf) :=
          mul_le_mul_of_nonneg_left (kf a b) (mul_nonneg (mul_nonneg hC (pow_nonneg wc _)) (pow_nonneg wa _))
      _ = _ := by ring
  have key' : ∀ a b c, Lib.Ward.n3 (f a b * g b c) * (1 + enorm4 (pb b)) ^ 6 ≤
      C * Cf * ((1 + enorm4 (pa a)) ^ (K + 6 + mf) * (1 + enorm4 (pc c)) ^ K) := fun a b c =>
    (mul_le_mul_of_nonneg_right (Lib.Ward.n3_mul_le _ _) (pow_nonneg (Lib.Ward.wt_nn _) 6)).trans (key a b c)
  refine ⟨fun a c => (hb.summable_of (fun b => mul_nonneg (Lib.Ward.n3_nonneg _) (Lib.Ward.n3_nonneg _)) (key a · c)).1, K + 6 + mf, C * Cf * Lib.Ward.IsWt.Z (fun b => 1 + enorm4 (pb b)),
    mul_nonneg (mul_nonneg hC hCf) hb.Z_nonneg, fun a c => ?_⟩
  refine (hb.sm_of (key' a · c)).2.trans ?_
  have p : (1 + enorm4 (pc c)) ^ K ≤ (1 + enorm4 (pc c)) ^ (K + 6 + mf) :=
    pow_le_pow_right₀ (Lib.Ward.wt_one _) (by omega)
  have := Lib.Ward.wt_nn (pa a)
  calc C * Cf * ((1 + enorm4 (pa a)) ^ (K + 6 + mf) * (1 + enorm4 (pc c)) ^ K) * Lib.Ward.IsWt.Z (fun b => 1 + enorm4 (pb b))
      = C * Cf * Lib.Ward.IsWt.Z (fun b => 1 + enorm4 (pb b)) * ((1 + enorm4 (pa a)) ^ (K + 6 + mf) * (1 + enorm4 (pc c)) ^ K) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p (by positivity))
        (mul_nonneg (mul_nonneg hC hCf) hb.Z_nonneg)

theorem C2.smul {N : ℕ} {A B : Type} {X : Lie N} {dA : SiteData A} {dB : SiteData B}
    {f : A × LieIdx N → B × LieIdx N → Lib.Ward.T3} (hf : Lib.Ward.C2 X dA dB f) (c : ℝ) :
    Lib.Ward.C2 X dA dB (fun p q => c • f p q) := fun u s s' r r' => by
  show c • f _ _ = _
  rw [hf]; simp only [tw_smul]

end YMFlow.M3.Proofs.Reduction
