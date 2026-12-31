module

public import SigmaModel.Proofs.Mob.RadialReduction.TupleBounds

/-! L5192–L5237. Realize each local replacement with its periodic averaging geometry. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped Matrix ENNReal NNReal

open Classical in
/-- The common rank-uniform energy bound for one actual group replacement. -/
theorem group_step_on_periods (p : ℝ≥0) (hp : 2 ≤ p) (d : ℕ) :
    ∃ C₀ > (0:ℝ), ∀ {n L u j : ℕ} [NeZero L] (_hn : 3 ≤ n)
      (φ : ℝ → ℝ) (_hL : 24576 ≤ L) (b : ℕ → ℝ) (β : ℝ) (Ag : ℕ → ℝ)
      (B U E Q₁ Cd acc T : ℝ) (R : ℕ) (levels : Finset ℕ) (periods : Set TuplePeriod)
      (_h : TupleTransportBounds n L d j φ b β Ag p B U E Q₁ Cd acc T R levels periods)
      (_hu : u ∈ levels) (o : Fin d → Lattice)
      (_ho : ∀ a, o a ∈ spinWindow 0 (L^(j-u)))
      (F : GroupState (Finset.univ : Finset (Fin d)) o (spinRadius 1 (b u)) n B),
      ∃ G : GroupState (Finset.univ : Finset (Fin d))
        (fun a => (ordinaryGrid φ L).index (o a)) (spinRadius 1 (b (u+1))) n B,
        ∀ t ∈ periods, ∀ (huk : u < t.k) (J : Fin d → Fin n),
          SpinLpLe (t.X.locHistoryLaw (n := n) (fun _ => ordinaryGrid φ L) b β t.k) p
            (fun q => (t.cells.card:ℝ)⁻¹ * ∑ x ∈ t.cells,
              (groupProduct F (fun y => q ⟨u,by omega⟩
                ((t.X.per u).proj (tupleShift φ L j u x+y))) J -
              groupProduct G (fun y => q ⟨u+1,by omega⟩
                ((t.X.per (u+1)).proj (tupleShift φ L j (u+1) x+y))) J))
            (C₀*(Real.sqrt ((d:ℝ)*U*((d:ℝ)*B))*((d:ℝ)*Q₁) /
              Real.sqrt t.cells.card + (d:ℝ)*E)) := by
  classical
  obtain ⟨C₀,hC₀,hgroup⟩ := uniform_group_step (I := Fin d) p hp
  refine ⟨C₀,hC₀,?_⟩
  intro n L u j _ hn φ hL b β Ag B U E Q₁ Cd acc T R levels periods h hu o ho F
  obtain ⟨huj,hbu,hbu',hbB,hratio⟩ := h.strength u hu
  have hL' : 0 < L := by omega
  have hperiod (t : TuplePeriod) (ht : t ∈ periods) :
      u < t.k ∧ t.X.IsCompatible (fun _ => ordinaryGrid φ L) t.k ∧
      (∀ v < t.k, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b v) ∧ 0 < t.cells.card := by
    obtain ⟨hjk,hX,hreg,a,ha⟩ := h.compatible t ht
    refine ⟨huj.trans_le hjk,hX,hreg,?_⟩
    rw [ha]
    exact Finset.card_pos.mpr (SpinMeanProof.descendants_nonempty (pow_pos hL' _) _ _)
  have hU C (hC : C ∈ F.1.1) :
      Cd*spinNoise (b u)^2*((spinWindow (o C.2)
        (groupRadius (fun _ => 1) (spinRadius 1 (b u)) C)).card:ℝ)*((d:ℝ)*B) ≤ U := by
    have hc : C.1.card ≤ d := by simpa using Finset.card_le_card (F.2.1.subset C hC)
    rw [groupRadius_one,← radius_nat_mul]
    exact h.field u hu _ (by have := pow_pos (by decide : 0 < (24:ℕ)) C.1.card; omega)
      (pow_le_pow_right₀ (by decide : 1 ≤ (24:ℕ)) hc) _
  obtain ⟨G,hG⟩ := hgroup (n := n) (L := L) (u := u) (d := d)
    hn φ hL b β Ag Finset.univ (by simp) o B h.B_nonneg hbu' hbu hbB hratio F
    U E (d*Q₁) Cd acc T h.U_nonneg h.E_nonneg
    (mul_nonneg (Nat.cast_nonneg _) h.Q_nonneg) h.Cd_nonneg h.T_nonneg
    levels hu periods h.predictor hU (h.error u hu) (tupleShift φ L j (u+1))
    hperiod (fun t ht => (period_group_geometry h hu F ho t ht).1)
    (fun t ht o a ha haa => h.tail t ht u hu o a ha haa)
    (fun t ht => (period_group_geometry h hu F ho t ht).2)
  refine ⟨G,fun t ht huk J => ?_⟩
  have hh := hG t ht huk J
  convert hh using 1
  funext q
  simp_rw [tupleShift_succ huj]

open Classical in
/-- The same budget for a replacement after the merger, with the radius halved. -/
theorem single_step_on_periods (p : ℝ≥0) (hp : 2 ≤ p) :
    ∃ C₀ > (0:ℝ), ∀ {n L d u j a : ℕ} [NeZero L] (_hn : 3 ≤ n)
      (_hd : 0 < d) (_ha : 1 ≤ a) (_haa : a ≤ 24^d)
      (φ : ℝ → ℝ) (b : ℕ → ℝ) (β : ℝ) (Ag : ℕ → ℝ)
      (B U E Q₁ Cd acc T : ℝ) (R : ℕ) (levels : Finset ℕ) (periods : Set TuplePeriod)
      (_h : TupleTransportBounds n L d j φ b β Ag p B U E Q₁ Cd acc T R levels periods)
      (_hu : u ∈ levels) (o : Lattice) (_ho : o ∈ spinWindow 0 (L^(j-u)))
      (F : LocalTest (spinWindow o (spinRadius a (b u))) n d 1 ((d:ℝ)*B)),
      ∃ G : LocalTest (spinWindow ((ordinaryGrid φ L).index o)
        (spinOutputRadius a (b (u+1)))) n d 1 ((d:ℝ)*B),
        ∀ t ∈ periods, ∀ (huk : u < t.k) (J : Fin d → Fin n),
          SpinLpLe (t.X.locHistoryLaw (n := n) (fun _ => ordinaryGrid φ L) b β t.k) p
            (fun q => (t.cells.card:ℝ)⁻¹ * ∑ x ∈ t.cells,
              (F.test (fun y => q ⟨u,by omega⟩
                ((t.X.per u).proj (tupleShift φ L j u x+y.1))) J -
              G.test (fun y => q ⟨u+1,by omega⟩
                ((t.X.per (u+1)).proj (tupleShift φ L j (u+1) x+y.1))) J))
            (C₀*(Real.sqrt ((d:ℝ)*U*((d:ℝ)*B))*((d:ℝ)*Q₁) /
              Real.sqrt t.cells.card + (d:ℝ)*E)) := by
  classical
  obtain ⟨C₀,hC₀,hsingle⟩ := uniform_single_stage p hp
  refine ⟨C₀,hC₀,?_⟩
  intro n L d u j a _ hn hd ha haa φ b β Ag B U E Q₁ Cd acc T R levels periods h hu o ho F
  obtain ⟨huj,hbu,hbu',hbB,hratio⟩ := h.strength u hu
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hperiod (t : TuplePeriod) (ht : t ∈ periods) :
      u < t.k ∧ t.X.IsCompatible (fun _ => ordinaryGrid φ L) t.k ∧
      (∀ v < t.k, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b v) ∧ 0 < t.cells.card := by
    obtain ⟨hjk,hX,hreg,Y,hY⟩ := h.compatible t ht
    refine ⟨huj.trans_le hjk,hX,hreg,?_⟩
    rw [hY]
    exact Finset.card_pos.mpr (SpinMeanProof.descendants_nonempty
      (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _) _ _)
  obtain ⟨Q,hQ,hdiv⟩ := h.predictor u hu d a (by omega) le_rfl ha haa o ((d:ℝ)*B) F
  obtain ⟨G,hG⟩ := hsingle (n := n) (l := d) (L := L) (i := u)
    (r := spinRadius a (b u)) (R' := spinOutputRadius a (b (u+1)))
    hn φ b β Ag o ((d:ℝ)*B) (mul_nonneg (Nat.cast_nonneg _) h.B_nonneg)
    hbu' hbu (hbB.trans (le_mul_of_one_le_left h.B_nonneg hd')) F Q hQ
    Cd acc T Q₁ h.Cd_nonneg h.T_nonneg h.Q_nonneg (tupleShift φ L j (u+1)) periods
    hperiod (fun t ht => (period_single_geometry h hu ha haa o ho t ht).1)
    (fun t ht x _ => hdiv t ht _) (fun t ht x _ => h.tail t ht u hu _ a ha haa)
    (fun t ht => (period_single_geometry h hu ha haa o ho t ht).2)
  refine ⟨G,fun t ht huk J => ?_⟩
  have hh := hG t ht huk J
  have he' : C₀*(Real.sqrt ((Cd*spinNoise (b u)^2*(spinWindow o (spinRadius a (b u))).card*
        ((d:ℝ)*B))*((d:ℝ)*B))*Q₁ / Real.sqrt t.cells.card +
        (Cd*(b u)^(-acc)*(1+(d:ℝ)*B)+2*T)) ≤
      C₀*(Real.sqrt ((d:ℝ)*U*((d:ℝ)*B))*((d:ℝ)*Q₁) /
        Real.sqrt t.cells.card + (d:ℝ)*E) := by
    have hB := h.B_nonneg
    have hU := h.U_nonneg
    have hQ := h.Q_nonneg
    have hE := h.E_nonneg
    have hroot : Real.sqrt ((Cd*spinNoise (b u)^2*(spinWindow o (spinRadius a (b u))).card*
          ((d:ℝ)*B))*((d:ℝ)*B)) ≤ Real.sqrt ((d:ℝ)*U*((d:ℝ)*B)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        ((h.field u hu a ha haa o).trans (le_mul_of_one_le_left hU hd'))
        (show 0 ≤ (d:ℝ)*B from mul_nonneg (Nat.cast_nonneg _) hB))
    exact mul_le_mul_of_nonneg_left (add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul hroot (le_mul_of_one_le_left hQ hd')
        hQ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      ((h.error u hu).trans (le_mul_of_one_le_left hE hd'))) hC₀.le
  simp_rw [tupleShift_succ huj] at hh
  exact ⟨hh.1,hh.2.trans (ENNReal.ofReal_le_ofReal he')⟩

end SigmaModel.MobRadialReduction
