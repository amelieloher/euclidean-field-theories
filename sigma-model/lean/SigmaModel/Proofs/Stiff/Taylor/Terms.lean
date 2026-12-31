module

public import SigmaModel.Proofs.Stiff.Taylor.Setting

/-!
# Orders of the elementary variables (ConditionalTaylor, P2:L2532–2536)

Jet bounds through order four for the truncated coordinate (order one), the aligned spins
(derivatives of order one), their differences (order one) and the radial defects (order two).
All constants are chosen before the grid.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix

namespace SigmaModel.ConditionalTaylor

open SigmaModel.Compact SigmaModel.Stiff

namespace Pt

variable {K : Consts} {d : ℕ} (P : Pt K d)

theorem read_dir (x : P.g.X) (i : Fin P.m) :
    ‖P.read x (P.dir i)‖ ≤ 1 ∧ (P.read x (P.dir i) ≠ 0 → P.I i = .inl x) := by
  have h : P.read x (P.dir i) = if P.I i = .inl x then (P.v i).1 else 0 := by
    rw [read_apply]
    unfold dir
    rcases hI : P.I i with y | Y
    · by_cases hxy : x = y
      · subst hxy
        simp only [ite_true]
        ext k
        simp [euclidSite]
      · have : ¬ (Sum.inl y : P.g.X ⊕ P.g.Y) = Sum.inl x := fun h => hxy (Sum.inl.inj h).symm
        simp only [this, ite_false]
        ext k
        simp [euclidSite, hxy]
    · simp only [reduceCtorEq, ite_false]
      ext k
      simp [euclidSite]
  rw [h]
  split_ifs with hx
  · exact ⟨(P.unit i).1, fun _ => hx⟩
  · exact ⟨by simp, fun h => absurd rfl h⟩

theorem field_dir (Y : P.g.Y) (i : Fin P.m) :
    ‖(P.dir i).1 Y‖ ≤ 1 ∧ ((P.dir i).1 Y ≠ 0 → P.I i = .inr Y) := by
  have h : (P.dir i).1 Y = if P.I i = .inr Y then (P.v i).2 else 0 := by
    unfold dir
    rcases hI : P.I i with y | Y'
    · simp
    · by_cases hY : Y = Y'
      · subst hY
        simp
      · have : ¬ (Sum.inr Y' : P.g.X ⊕ P.g.Y) = Sum.inr Y := fun h => hY (Sum.inr.inj h).symm
        simp only [this, ite_false]
        rw [Pi.single_eq_of_ne hY]
  rw [h]
  split_ifs with hx
  · exact ⟨(P.unit i).2, fun _ => hx⟩
  · exact ⟨by simp, fun h => absurd rfl h⟩

theorem dist_self' (Y : P.g.Y) : P.dist Y Y = 0 := by
  change ((siteDist Y Y : ℕ) : ℝ) = 0
  rw [(Bg.PathGeometry.dist_zero_iff Y Y).mpr rfl, Nat.cast_zero]

theorem dist_nonneg' (Y Y' : P.g.Y) : 0 ≤ P.dist Y Y' := Nat.cast_nonneg _

/-- A linear reading supported at the labels of one block has derivatives of order one. -/
theorem bd_linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (z : P.g.Y)
    (L : P.Par →L[ℝ] F)
    (hL : ∀ i, ‖L (P.dir i)‖ ≤ 1 ∧ (L (P.dir i) ≠ 0 → P.lab i = z)) :
    P.Q.Bd z 4 (fun p => L p - L P.p₀) 1 1 0 := by
  have h : P.Q.DJ z 4 L 1 1 0 := by
    refine JetData.DJ_clm L zero_le_one fun i => ?_
    rw [one_mul, sub_self, zpow_zero, one_mul]
    by_cases h0 : L (P.dir i) = 0
    · change ‖L (P.dir i)‖ ≤ _
      rw [h0, norm_zero]
      exact Real.exp_nonneg _
    · change ‖L (P.dir i)‖ ≤ Real.exp (-K.r * P.dist z (P.lab i))
      rw [(hL i).2 h0, P.dist_self', mul_zero, Real.exp_zero]
      exact (hL i).1
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => L p - L P.p₀) P.Q.U :=
    (L.contDiff.sub contDiff_const).contDiffOn
  refine JetData.bd_of_DJ hs zero_le_one (fun a ha haN J => ?_) ?_
  · rw [JetData.jet_sub_const L.contDiff.contDiffOn _ (by omega)]
    exact h a ha haN J
  · change ‖L P.p₀ - L P.p₀‖ ≤ 1 * P.τ ^ (1 : ℤ)
    rw [sub_self, norm_zero, one_mul]
    exact (zpow_pos P.τ_pos _).le

/-- Moment sums of the prediction kernel with an exponential weight. -/
theorem sum_P_exp (x : P.g.X) (k : ℕ) (hk : k ≤ 2) :
    ∑ Y, |P.g.P P.D.φ P.D.incoming.K x Y| * ((1 + P.dist (P.g.index x) Y) ^ k *
      Real.exp (2 * K.r * P.dist (P.g.index x) Y)) ≤ K.B * K.S := by
  have h := mul_le_mul_of_nonneg_left (P.moment_le k hk (P.g.index x)) K.B_pos.le
  rw [Finset.mul_sum] at h
  refine le_trans (Finset.sum_le_sum fun Y _ => ?_) h
  have hd := P.dist_nonneg' (P.g.index x) Y
  have he : Real.exp (-K.a * P.dist (P.g.index x) Y) *
      Real.exp (2 * K.r * P.dist (P.g.index x) Y) ≤
        Real.exp (-(K.a / 2) * P.dist (P.g.index x) Y) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 := K.r_le
    have h2 := K.a_pos
    nlinarith [mul_le_mul_of_nonneg_right (show 2 * K.r ≤ K.a / 2 by linarith) hd]
  refine (mul_le_mul_of_nonneg_right (P.P_le x Y) (by positivity)).trans ?_
  refine le_of_eq_of_le (b := K.B * ((1 + P.dist (P.g.index x) Y) ^ k *
    (Real.exp (-K.a * P.dist (P.g.index x) Y) *
      Real.exp (2 * K.r * P.dist (P.g.index x) Y)))) (by ring) ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) K.B_pos.le

theorem Γ_nonneg {χ : PassProfile (1/32) (1/16)} (F : Funs d χ) : 0 ≤ F.Γ :=
  zero_le_one.trans F.one_le

variable (F : Funs d K.χ)

include F

theorem uu_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d,
    ∀ x, P.Q.Bd (P.g.index x) 4 (P.uu x) 1 C 0 := by
  have hΓ := Γ_nonneg F
  let C₁ := JetData.compConst 4 F.Γ 1
  have hC₁ : 0 ≤ C₁ := JetData.compConst_nonneg hΓ _
  refine ⟨2 ^ 4 * 1 * max C₁ F.Γ, by positivity, fun P x => ?_⟩
  let L : P.Par →L[ℝ] Amb d := P.τ⁻¹ • P.read x
  have hτ : 0 < P.τ := P.τ_pos
  have hL : P.Q.DJ (P.g.index x) 4 L 0 1 0 := by
    refine JetData.DJ_clm L zero_le_one fun i => ?_
    change ‖P.τ⁻¹ • P.read x (P.dir i)‖ ≤
      1 * P.τ ^ ((0 : ℤ) - 1) * Real.exp (-K.r * P.dist (P.g.index x) (P.lab i))
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, one_mul, zero_sub, zpow_neg_one]
    by_cases h0 : P.read x (P.dir i) = 0
    · rw [h0, norm_zero, mul_zero]
      positivity
    · have hI := (P.read_dir x i).2 h0
      have hlab : P.lab i = P.g.index x := by
        change blockLabel P.g (P.I i) = _
        rw [hI]; rfl
      rw [hlab, P.dist_self', mul_zero, Real.exp_zero]
      exact mul_le_mul_of_nonneg_left (P.read_dir x i).1 (by positivity)
  have htr : cutMap (d := d) P.D.trunc = cutMap K.χ := by rw [P.trunc]
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => cutMap K.χ (L p)) P.Q.U :=
    ((cutMap_smooth K.χ).comp L.contDiff).contDiffOn
  have hcomp : P.Q.DJ (P.g.index x) 4 (fun p => cutMap K.χ (L p)) 0 C₁ 0 :=
    JetData.DJ_comp (W := univ) isOpen_univ (cutMap_smooth K.χ).contDiffOn L.contDiff.contDiffOn
      (mem_univ _) hΓ (fun k hk => F.cutB _ k hk) hL zero_le_one le_rfl
  have hbd : P.Q.Bd (P.g.index x) 4 (fun p => cutMap K.χ (L p)) 0 (max C₁ F.Γ) 0 := by
    refine JetData.bd_of_DJ hsm (le_max_of_le_left hC₁)
      (hcomp.mono le_rfl le_rfl hC₁ (le_max_left _ _)) ?_
    change ‖cutMap K.χ (L P.p₀)‖ ≤ max C₁ F.Γ * P.τ ^ (0 : ℤ)
    rw [zpow_zero, mul_one]
    have h := F.cutB (L P.p₀) 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at h
    exact h.trans (le_max_right _ _)
  have hc : P.Q.Bd (P.g.index x) 4 (fun _ => (P.τ : ℝ)) 1 1 0 := by
    refine JetData.Bd.const zero_le_one ?_
    change ‖P.τ‖ ≤ 1 * P.τ ^ (1 : ℤ)
    rw [Real.norm_of_nonneg hτ.le, one_mul, zpow_one]
  have h := hc.smul_fun hbd
  refine h.congr fun p _ => ?_
  rw [P.uu_eq, htr]
  rfl

theorem Vh_sub_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d,
    ∀ Y, P.Q.Bd Y 4 (fun p => P.Vh Y p - P.Vh Y P.p₀) 1 C 0 := by
  have hΓ := Γ_nonneg F
  refine ⟨JetData.compConst 4 F.Γ 1, JetData.compConst_nonneg hΓ _, fun P Y => ?_⟩
  let L : P.Par →L[ℝ] Amb (d+1) := (ContinuousLinearMap.proj Y).comp
    (ContinuousLinearMap.fst ℝ (P.g.Y → Amb (d+1)) (EuclidCoords P.g.X d))
  have hlin : P.Q.Bd Y 4 (fun p => L p - L P.p₀) 1 1 0 := by
    refine P.bd_linear Y L fun i => ⟨(P.field_dir Y i).1, fun h => ?_⟩
    change blockLabel P.g (P.I i) = Y
    rw [(P.field_dir Y i).2 h]; rfl
  have h0 : L P.p₀ = (P.V Y : Amb (d+1)) := rfl
  refine JetData.bd_comp_sub (g := hat) (f := L) (W := {v | v ≠ 0}) isOpen_ne
    (hat_contDiffOn _) L.contDiff.contDiffOn (fun p hp => P.V_ne hp Y) hΓ (fun k hk => ?_)
    hlin zero_le_one
  refine F.hatB _ ?_ k hk
  change (1/2 ≤ ‖L P.p₀‖ ∧ ‖L P.p₀‖ ≤ 2)
  rw [h0, norm_spin]
  norm_num

theorem PV_sub_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d,
    ∀ x, P.Q.Bd (P.g.index x) 4 (fun p => P.PV x p - P.PV x P.p₀) 1 C 0 := by
  obtain ⟨CV, hCV, hV⟩ := Vh_sub_bd F
  have hBS : 0 ≤ K.B := K.B_pos.le
  have hS : 0 ≤ K.S := zero_le_one.trans K.S_pos
  refine ⟨CV * (K.B * K.S), by positivity, fun P x => ?_⟩
  have h := JetData.Bd.sum (Q := P.Q) (z := P.g.index x) (N := 4) (κ := 1) (ρ := 0)
    (Finset.univ : Finset P.g.Y)
    (f := fun Y p => P.g.P P.D.φ P.D.incoming.K x Y • (P.Vh Y p - P.Vh Y P.p₀))
    (c := fun Y => |P.g.P P.D.φ P.D.incoming.K x Y| *
      (CV * Real.exp (K.r * P.dist (P.g.index x) Y)))
    fun Y _ => (((hV P Y).anchor (P.g.index x)).const_smul _)
  have h' : P.Q.Bd (P.g.index x) 4 (fun p => P.PV x p - P.PV x P.p₀) 1
      (∑ Y, |P.g.P P.D.φ P.D.incoming.K x Y| *
        (CV * Real.exp (K.r * P.dist (P.g.index x) Y))) 0 := by
    refine h.congr fun p _ => ?_
    simp only [PV, smul_sub, Finset.sum_sub_distrib]
  refine h'.mono le_rfl le_rfl ?_
  have hs := mul_le_mul_of_nonneg_left (P.sum_P_exp x 0 (by norm_num)) hCV
  rw [Finset.mul_sum] at hs
  refine le_trans (Finset.sum_le_sum fun Y _ => ?_) hs
  rw [pow_zero, one_mul]
  have hd := P.dist_nonneg' (P.g.index x) Y
  have he : Real.exp (K.r * P.dist (P.g.index x) Y) ≤
      Real.exp (2 * K.r * P.dist (P.g.index x) Y) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg K.r_nonneg hd])
  refine le_of_eq_of_le (mul_left_comm _ _ _) ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (abs_nonneg _)) hCV

theorem PV_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d,
    ∀ x, P.Q.Bd (P.g.index x) 4 (P.PV x) 0 C 0 := by
  obtain ⟨C, hC, h⟩ := PV_sub_bd F
  refine ⟨C + 5/4, by positivity, fun P x => ?_⟩
  refine JetData.bd_of_sub (h P x) zero_le_one ?_
  change ‖P.PV x P.p₀‖ ≤ 5/4
  rw [P.PV_base]
  exact (P.PV0_norm x).2

theorem Th_sub_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d,
    ∀ x, P.Q.Bd (P.g.index x) 4 (fun p => P.Th x p - P.T0 x) 1 C 0 := by
  obtain ⟨CP, hCP, hP⟩ := PV_sub_bd F
  have hΓ := Γ_nonneg F
  refine ⟨JetData.compConst 4 F.Γ CP, JetData.compConst_nonneg hΓ _, fun P x => ?_⟩
  have hPs : ContDiffOn ℝ (⊤ : ℕ∞) (P.PV x) P.Q.U :=
    ((hP P x).smooth.add (contDiffOn_const (c := P.PV x P.p₀))).congr
      fun p _ => (sub_add_cancel _ _).symm
  have h := JetData.bd_comp_sub (g := hat) (f := P.PV x) (W := {v | v ≠ 0}) (Γ := F.Γ)
    isOpen_ne (hat_contDiffOn _) hPs
    (fun p hp => P.PV_ne hp x) hΓ (fun k hk => by
      refine F.hatB _ ?_ k hk
      change (1/2 ≤ ‖P.PV x P.p₀‖ ∧ ‖P.PV x P.p₀‖ ≤ 2)
      rw [P.PV_base]
      have := P.PV0_norm x
      constructor <;> linarith) (hP P x) zero_le_one
  refine h.congr fun p _ => ?_
  change P.Th x p - P.T0 x = P.Th x p - P.Th x P.p₀
  rw [P.Th_base]

theorem Th_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d,
    ∀ x, P.Q.Bd (P.g.index x) 4 (P.Th x) 0 C 0 := by
  obtain ⟨C, hC, h⟩ := Th_sub_bd F
  refine ⟨C + 1, by positivity, fun P x => ?_⟩
  have h' : P.Q.Bd (P.g.index x) 4 (fun p => P.Th x p - P.Th x P.p₀) 1 C 0 := by
    rw [P.Th_base]; exact h P x
  refine JetData.bd_of_sub h' zero_le_one ?_
  change ‖P.Th x P.p₀‖ ≤ 1
  rw [P.Th_base, P.norm_T0]

/-- The difference of two coarse fields. -/
theorem W_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d, ∀ (x : P.g.X) (Y : P.g.Y),
    P.Q.Bd (P.g.index x) 4 (fun p => P.Vh Y p - P.Vh (P.g.index x) p) 1
      (C * ((1 + P.dist (P.g.index x) Y) *
        Real.exp (K.r * P.dist (P.g.index x) Y))) 0 := by
  obtain ⟨CV, hCV, hV⟩ := Vh_sub_bd F
  refine ⟨2 * CV + 2, by positivity, fun P x Y => ?_⟩
  set o := P.g.index x with ho
  set δ := P.dist o Y with hδ
  have hδ0 : 0 ≤ δ := P.dist_nonneg' o Y
  have hτ : 0 < P.τ := P.τ_pos
  have h1 := (hV P Y).anchor o
  have h2 := hV P o
  have h3 : P.Q.Bd o 4 (fun _ => P.Vh Y P.p₀ - P.Vh o P.p₀) 1 (2 * δ) 0 := by
    refine JetData.Bd.const (by positivity) ?_
    change ‖P.Vh Y P.p₀ - P.Vh o P.p₀‖ ≤ 2 * δ * P.τ ^ (1 : ℤ)
    rw [P.Vh_base, P.Vh_base, zpow_one]
    exact (P.V_sub o Y).trans_eq (by rw [hδ]; ring)
  have h := (h1.sub h2).add h3
  refine (h.congr fun p _ => by abel).mono le_rfl le_rfl ?_
  change CV * Real.exp (K.r * δ) + CV + 2 * δ ≤ (2 * CV + 2) * ((1 + δ) * Real.exp (K.r * δ))
  have he : 1 ≤ Real.exp (K.r * δ) := Real.one_le_exp (mul_nonneg K.r_nonneg hδ0)
  have h1 : CV ≤ CV * Real.exp (K.r * δ) := le_mul_of_one_le_right hCV he
  have h2 : δ ≤ δ * Real.exp (K.r * δ) := le_mul_of_one_le_right hδ0 he
  have h3 : 0 ≤ CV * Real.exp (K.r * δ) * δ :=
    mul_nonneg (mul_nonneg hCV (Real.exp_nonneg _)) hδ0
  nlinarith [Real.exp_nonneg (K.r * δ)]

/-- A norm close to one has the order of the defect of its square. -/
theorem norm_sub_one_bd {z : P.g.Y} {f : P.Par → Amb (d+1)} {Ct : ℝ}
    (ht : P.Q.Bd z 4 (fun p => ‖f p‖ ^ 2 - 1) 2 Ct 0) (hf : ∀ p ∈ P.Q.U, f p ≠ 0)
    (h0 : 3 / 4 ≤ ‖f P.p₀‖ ∧ ‖f P.p₀‖ ≤ 5 / 4) :
    P.Q.Bd z 4 (fun p => ‖f p‖ - 1) 2 (max Ct (JetData.compConst 4 F.Γ Ct)) 0 := by
  have h := JetData.bd_comp (g := fun s : ℝ => Real.sqrt (1 + s) - 1) (W := Ioi (-1))
    (Γ := F.Γ) (V := Ct) (κ := 2) (C := Ct) isOpen_Ioi add_contDiffOn ht.smooth
    (fun p hp => by
      have h := norm_pos_iff.mpr (hf p hp)
      change -1 < ‖f p‖ ^ 2 - 1
      nlinarith) (Γ_nonneg F)
    (fun k hk => by
      refine F.addB _ ?_ k hk
      change ‖f P.p₀‖ ^ 2 - 1 ∈ Icc (-(1/2) : ℝ) 1
      constructor <;> nlinarith [h0.1, h0.2]) ht.toDJ ht.nonneg (by norm_num)
    (by
      have hv := ht.value
      change |Real.sqrt (1 + (‖f P.p₀‖ ^ 2 - 1)) - 1| ≤ Ct * P.τ ^ (2 : ℤ)
      change |‖f P.p₀‖ ^ 2 - 1| ≤ Ct * P.τ ^ (2 : ℤ) at hv
      refine le_trans ?_ hv
      rw [add_sub_cancel, Real.sqrt_sq (norm_nonneg _)]
      have h0 := norm_nonneg (f P.p₀)
      rw [show ‖f P.p₀‖ ^ 2 - 1 = (‖f P.p₀‖ - 1) * (‖f P.p₀‖ + 1) by ring,
        abs_mul, abs_of_nonneg (show 0 ≤ ‖f P.p₀‖ + 1 by positivity)]
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith))
    ht.nonneg
  refine h.congr fun p _ => ?_
  simp only [add_sub_cancel, Real.sqrt_sq (norm_nonneg _)]

/-- The defect of the length of the prediction. -/
theorem sigma_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d,
    ∀ x, P.Q.Bd (P.g.index x) 4 (fun p => ‖P.PV x p‖ - 1) 2 C 0 := by
  obtain ⟨CW, hCW, hW⟩ := W_bd F
  have hΓ := Γ_nonneg F
  have hB : 0 ≤ K.B := K.B_pos.le
  have hS : 0 ≤ K.S := zero_le_one.trans K.S_pos
  let Ct : ℝ := 2 ^ 4 * (CW * (K.B * K.S)) * (CW * (K.B * K.S)) + 2 ^ 4 * CW ^ 2 * (K.B * K.S)
  refine ⟨max Ct (JetData.compConst 4 F.Γ Ct), ?_, fun P x => ?_⟩
  · exact le_max_of_le_right (JetData.compConst_nonneg hΓ _)
  set o := P.g.index x with ho
  let c : P.g.Y → ℝ := fun Y => P.g.P P.D.φ P.D.incoming.K x Y
  let w : P.g.Y → ℝ := fun Y => CW * ((1 + P.dist o Y) * Real.exp (K.r * P.dist o Y))
  let Wd : P.g.Y → P.Par → Amb (d+1) := fun Y p => P.Vh Y p - P.Vh o p
  have hWd (Y) : P.Q.Bd o 4 (Wd Y) 1 (w Y) 0 := hW P x Y
  have hsum1 : ∑ Y, |c Y| * w Y ≤ CW * (K.B * K.S) := by
    have h := mul_le_mul_of_nonneg_left (P.sum_P_exp x 1 (by norm_num)) hCW
    rw [Finset.mul_sum] at h
    refine le_trans (Finset.sum_le_sum fun Y _ => ?_) h
    have hd := P.dist_nonneg' o Y
    have he : Real.exp (K.r * P.dist o Y) ≤ Real.exp (2 * K.r * P.dist o Y) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg K.r_nonneg hd])
    change |c Y| * (CW * ((1 + P.dist o Y) * Real.exp (K.r * P.dist o Y))) ≤
      CW * (|c Y| * ((1 + P.dist o Y) ^ 1 * Real.exp (2 * K.r * P.dist o Y)))
    rw [pow_one, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (by positivity)) (abs_nonneg _)) hCW
  have hsum2 : ∑ Y, |c Y| * (2 ^ 4 * w Y * w Y) ≤ 2 ^ 4 * CW ^ 2 * (K.B * K.S) := by
    have h := mul_le_mul_of_nonneg_left (P.sum_P_exp x 2 le_rfl)
      (show 0 ≤ 2 ^ 4 * CW ^ 2 by positivity)
    rw [Finset.mul_sum] at h
    refine le_trans (Finset.sum_le_sum fun Y _ => le_of_eq ?_) h
    have he : Real.exp (K.r * P.dist o Y) * Real.exp (K.r * P.dist o Y) =
        Real.exp (2 * K.r * P.dist o Y) := by
      rw [← Real.exp_add]; congr 1; ring
    change |c Y| * (2 ^ 4 * w Y * w Y) =
      2 ^ 4 * CW ^ 2 * (|c Y| * ((1 + P.dist o Y) ^ 2 * Real.exp (2 * K.r * P.dist o Y)))
    rw [← he]
    simp only [w]
    ring
  have hS1 : P.Q.Bd o 4 (fun p => ∑ Y, c Y • Wd Y p) 1 (CW * (K.B * K.S)) 0 :=
    (JetData.Bd.sum (Q := P.Q) Finset.univ (f := fun Y p => c Y • Wd Y p)
      (c := fun Y => |c Y| * w Y) fun Y _ => (hWd Y).const_smul _).mono le_rfl le_rfl hsum1
  have hS2 : P.Q.Bd o 4 (fun p => ∑ Y, c Y • inner ℝ (Wd Y p) (Wd Y p)) 2
      (2 ^ 4 * CW ^ 2 * (K.B * K.S)) 0 :=
    (JetData.Bd.sum (Q := P.Q) Finset.univ (f := fun Y p => c Y • inner ℝ (Wd Y p) (Wd Y p))
      (c := fun Y => |c Y| * (2 ^ 4 * w Y * w Y))
      fun Y _ => ((hWd Y).inner (hWd Y)).const_smul _).mono le_rfl le_rfl hsum2
  have ht : P.Q.Bd o 4 (fun p => ‖P.PV x p‖ ^ 2 - 1) 2 Ct 0 := by
    refine ((hS1.inner hS1).sub hS2).congr fun p hp => ?_
    have h1 : ‖P.Vh o p‖ = 1 := P.norm_Vh hp o
    have h0 : ∑ Y, c Y = 1 := P.sum_one x
    have hS : ∑ Y, c Y • Wd Y p = P.PV x p - P.Vh o p := by
      simp only [Wd, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h0, one_smul]
      rfl
    have hQ : ∑ Y, c Y • inner ℝ (Wd Y p) (Wd Y p) =
        2 - 2 * inner ℝ (P.PV x p) (P.Vh o p) := by
      have he (Y) : c Y • inner ℝ (Wd Y p) (Wd Y p) =
          c Y * 2 - 2 * inner ℝ (c Y • P.Vh Y p) (P.Vh o p) := by
        rw [smul_eq_mul, real_inner_self_eq_norm_sq, real_inner_smul_left]
        simp only [Wd]
        rw [norm_sub_sq_real, P.norm_Vh hp Y, h1]
        ring
      simp only [he, Finset.sum_sub_distrib, ← Finset.sum_mul, h0, one_mul,
        ← Finset.mul_sum, ← sum_inner]
      rfl
    simp only
    rw [hS, hQ, real_inner_self_eq_norm_sq, norm_sub_sq_real, h1]
    ring
  refine P.norm_sub_one_bd F ht (fun p hp => P.PV_ne hp x) ?_
  rw [P.PV_base]
  exact P.PV0_norm x

/-- Order two scalar functions of the squared truncated coordinate. -/
theorem usq_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d,
    ∀ x, P.Q.Bd (P.g.index x) 4 (fun p => ‖P.uu x p‖ ^ 2) 2 C 0 := by
  obtain ⟨Cu, hCu, hu⟩ := uu_bd F
  refine ⟨2 ^ 4 * Cu * Cu, by positivity, fun P x => ?_⟩
  refine ((hu P x).inner (hu P x)).congr fun p _ => ?_
  exact (real_inner_self_eq_norm_sq _).symm

private theorem of_usq {g : ℝ → ℝ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Iio 1))
    (hb : ∀ s ∈ Icc (0 : ℝ) (1/2), ∀ k ≤ 4, ‖iteratedFDeriv ℝ k g s‖ ≤ F.Γ)
    (hv : ∀ s ∈ Icc (0 : ℝ) (1/2), |g s| ≤ 2 * s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d,
      ∀ x, P.Q.Bd (P.g.index x) 4 (fun p => g (‖P.uu x p‖ ^ 2)) 2 C 0 := by
  obtain ⟨Cu, hCu, hu⟩ := usq_bd F
  have hΓ := Γ_nonneg F
  refine ⟨max (2 * Cu) (JetData.compConst 4 F.Γ Cu), le_max_of_le_left (by positivity),
    fun P x => ?_⟩
  have hs (p : P.Par) : ‖P.uu x p‖ ^ 2 ∈ Icc (0 : ℝ) (1/2) :=
    ⟨sq_nonneg _, P.uu_sq_half x p⟩
  refine JetData.bd_comp (g := g) (W := Iio 1) isOpen_Iio hg (hu P x).smooth
    (fun p _ => lt_of_le_of_lt (hs p).2 (by norm_num)) hΓ (fun k hk => hb _ (hs _) k hk)
    (hu P x).toDJ hCu (by norm_num) ?_ (by positivity)
  have h := (hu P x).value
  change |‖P.uu x P.p₀‖ ^ 2| ≤ Cu * P.τ ^ (2 : ℤ) at h
  change |g (‖P.uu x P.p₀‖ ^ 2)| ≤ 2 * Cu * P.τ ^ (2 : ℤ)
  rw [abs_of_nonneg (sq_nonneg _)] at h
  refine (hv _ (hs _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem hh_sub_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d,
    ∀ x, P.Q.Bd (P.g.index x) 4 (fun p => P.hh x p - 1) 2 C 0 := by
  refine of_usq F (g := fun s => Real.sqrt (1 - s) - 1) sub_contDiffOn F.subB fun s hs => ?_
  have h := one_sub_sqrt_le hs.1 (show s ≤ 1 by linarith [hs.2])
  linarith [hs.1]

theorem log_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d,
    ∀ x, P.Q.Bd (P.g.index x) 4 (fun p => Real.log (1 - ‖P.uu x p‖ ^ 2)) 2 C 0 := by
  refine of_usq F (g := fun s => Real.log (1 - s)) log_contDiffOn F.logB fun s hs => ?_
  have h1 : 0 < 1 - s := by linarith [hs.2]
  have h2 := Real.one_sub_inv_le_log_of_pos h1
  have h3 : Real.log (1 - s) ≤ 0 := Real.log_nonpos h1.le (by linarith [hs.1])
  have h4 : (1 - s)⁻¹ ≤ 1 + 2 * s := by
    rw [inv_eq_one_div, div_le_iff₀ h1]
    nlinarith [hs.1, hs.2]
  rw [abs_of_nonpos h3]
  linarith

theorem hh_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d,
    ∀ x, P.Q.Bd (P.g.index x) 4 (P.hh x) 0 C 0 := by
  obtain ⟨C, hC, h⟩ := hh_sub_bd F
  refine ⟨C + 1, by positivity, fun P x => ?_⟩
  have h1 : P.Q.Bd (P.g.index x) 4 (fun _ => (1 : ℝ)) 0 1 0 :=
    JetData.Bd.const zero_le_one (by simp)
  refine (((h P x).mono le_rfl (by norm_num : (0 : ℤ) ≤ 2) le_rfl).add h1).congr fun p _ => ?_
  ring

/-- The radial defect `√(1-|u|²) - |PV|`. -/
theorem a_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d,
    ∀ x, P.Q.Bd (P.g.index x) 4 (fun p => P.hh x p - ‖P.PV x p‖) 2 C 0 := by
  obtain ⟨C₁, hC₁, h₁⟩ := hh_sub_bd F
  obtain ⟨C₂, hC₂, h₂⟩ := sigma_bd F
  refine ⟨C₁ + C₂, by positivity, fun P x => ?_⟩
  refine ((h₁ P x).sub (h₂ P x)).congr fun p _ => ?_
  ring

/-- Differences of aligned spins have order one. -/
theorem Th_diff_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d, ∀ x x' : P.g.X,
    P.Q.Bd (P.g.index x) 4 (fun p => P.Th x p - P.Th x' p) 1
      (C * Real.exp (2 * P.dist (P.g.index x) (P.g.index x'))) 0 := by
  obtain ⟨CT, hCT, hT⟩ := Th_sub_bd F
  have hB : 0 ≤ K.B := K.B_pos.le
  have hS : 0 ≤ K.S := zero_le_one.trans K.S_pos
  refine ⟨2 * CT + 8 * (K.B * K.S) + 1, by positivity, fun P x x' => ?_⟩
  set o := P.g.index x with ho
  set δ := P.dist o (P.g.index x') with hδ
  have hδ0 : 0 ≤ δ := P.dist_nonneg' _ _
  have h1 := hT P x
  have h2 := (hT P x').anchor o
  have h3 : P.Q.Bd o 4 (fun _ => P.T0 x - P.T0 x') 1 (8 * (K.B * K.S) + 2 * δ) 0 := by
    refine JetData.Bd.const (by positivity) ?_
    change ‖P.T0 x - P.T0 x'‖ ≤ (8 * (K.B * K.S) + 2 * δ) * P.τ ^ (1 : ℤ)
    rw [zpow_one, mul_comm]
    exact P.pred_sub x x'
  have h := (h1.sub h2).add h3
  refine (h.congr fun p _ => by abel).mono le_rfl le_rfl ?_
  change CT + CT * Real.exp (K.r * δ) + (8 * (K.B * K.S) + 2 * δ) ≤
    (2 * CT + 8 * (K.B * K.S) + 1) * Real.exp (2 * δ)
  have he : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by linarith)
  have he' : Real.exp (K.r * δ) ≤ Real.exp (2 * δ) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hδ0)
    linarith [K.r_le']
  have hl : 2 * δ ≤ Real.exp (2 * δ) := by linarith [Real.add_one_le_exp (2 * δ)]
  have a1 : CT ≤ CT * Real.exp (2 * δ) := le_mul_of_one_le_right hCT he
  have a2 := mul_le_mul_of_nonneg_left he' hCT
  have a3 : 8 * (K.B * K.S) ≤ 8 * (K.B * K.S) * Real.exp (2 * δ) :=
    le_mul_of_one_le_right (by positivity) he
  nlinarith

/-- The tangential part of a folded spin has order one. -/
theorem ex_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d,
    ∀ x, P.Q.Bd (P.g.index x) 4 (P.ex x) 1 C 0 := by
  obtain ⟨Cu, hCu, hu⟩ := uu_bd F
  obtain ⟨CT, hCT, hT⟩ := Th_bd F
  have hΓ := Γ_nonneg F
  let CD : ℝ := 2 ^ 4 * 1 * CT + 1
  let CI : ℝ := max F.Γ (JetData.compConst 4 F.Γ CD)
  let CN : ℝ := 2 ^ 4 * CT * Cu
  refine ⟨Cu + 2 ^ 4 * (2 ^ 4 * CN * CI) * (1 + CT), ?_, fun P x => ?_⟩
  · have : 0 ≤ CI := le_max_of_le_left hΓ
    have : 0 ≤ CN := by positivity
    positivity
  set o := P.g.index x with ho
  have hfu : P.Q.Bd o 4 (fun p => P.frameMap x (P.uu x p)) 1 Cu 0 :=
    ((hu P x).clm_comp (P.frameMap x)).mono le_rfl le_rfl
      (mul_le_of_le_one_left hCu (P.norm_frameMap_le x))
  have hT0 : P.Q.Bd o 4 (fun _ => P.T0 x) 0 1 0 := by
    refine JetData.Bd.const zero_le_one ?_
    rw [P.norm_T0, zpow_zero, one_mul]
  have h1 : P.Q.Bd o 4 (fun _ => (1 : ℝ)) 0 1 0 := JetData.Bd.const zero_le_one (by simp)
  have hD : P.Q.Bd o 4 (fun p => 1 + inner ℝ (P.T0 x) (P.Th x p)) 0 CD 0 :=
    (h1.add (hT0.inner (hT P x))).mono le_rfl (by norm_num) (le_of_eq (by simp only [CD]; ring))
  have hD0 : 1 + inner ℝ (P.T0 x) (P.Th x P.p₀) = 2 := by
    rw [P.Th_base, real_inner_self_eq_norm_sq, P.norm_T0]; norm_num
  have hI : P.Q.Bd o 4 (fun p => (1 + inner ℝ (P.T0 x) (P.Th x p))⁻¹) 0 CI 0 := by
    refine JetData.bd_comp (g := fun s : ℝ => s⁻¹) (W := Ioi 0) (V := F.Γ) isOpen_Ioi
      inv_contDiffOn hD.smooth (fun p hp => lt_trans one_pos ((P.good_of hp).2.2.1 x).1) hΓ
      (fun k hk => ?_) hD.toDJ hD.nonneg le_rfl ?_ hΓ
    · refine F.invB _ ?_ k hk
      change 1 + inner ℝ (P.T0 x) (P.Th x P.p₀) ∈ Icc (1/2 : ℝ) 4
      rw [hD0]
      constructor <;> norm_num
    · change ‖(1 + inner ℝ (P.T0 x) (P.Th x P.p₀))⁻¹‖ ≤ F.Γ * P.τ ^ (0 : ℤ)
      rw [hD0, zpow_zero, mul_one]
      norm_num
      linarith [F.one_le]
  have hN : P.Q.Bd o 4 (fun p => inner ℝ (P.Th x p) (P.frameMap x (P.uu x p))) 1 CN 0 :=
    (hT P x).inner hfu
  have hsum : P.Q.Bd o 4 (fun p => P.T0 x + P.Th x p) 0 (1 + CT) 0 := hT0.add (hT P x)
  have h := hfu.sub (((hN.mul hI).smul_fun hsum).mono le_rfl (by norm_num) le_rfl)
  refine h.congr fun p _ => ?_
  unfold ex transport
  rw [div_eq_mul_inv]

theorem qx_sub_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d,
    ∀ x, P.Q.Bd (P.g.index x) 4 (fun p => P.qx x p - P.qx x P.p₀) 1 C 0 := by
  obtain ⟨C₁, hC₁, h₁⟩ := Th_sub_bd F
  obtain ⟨CT, hCT, hT⟩ := Th_bd F
  obtain ⟨Ch, hCh, hh'⟩ := hh_sub_bd F
  obtain ⟨Ce, hCe, he⟩ := ex_bd F
  let Cm : ℝ := 2 ^ 4 * Ch * CT
  refine ⟨C₁ + (Cm + Cm) + (Ce + Ce), by positivity, fun P x => ?_⟩
  have hm := (((hh' P x).smul_fun (hT P x)).mono le_rfl (by norm_num : (1 : ℤ) ≤ 2 + 0)
    le_rfl).sub_value
  have h := ((h₁ P x).add hm).add (he P x).sub_value
  refine h.congr fun p _ => ?_
  have hq : ∀ p, P.qx x p = P.Th x p + (P.hh x p - 1) • P.Th x p + P.ex x p := by
    intro p
    rw [qx, sub_smul, one_smul]
    abel
  have h0 : (P.hh x P.p₀ - 1) • P.Th x P.p₀ + P.ex x P.p₀ + P.T0 x = P.qx x P.p₀ := by
    rw [hq, P.Th_base]
    abel
  change P.qx x p - P.qx x P.p₀ = (P.Th x p - P.T0 x) +
    ((P.hh x p - 1) • P.Th x p - (P.hh x P.p₀ - 1) • P.Th x P.p₀) + (P.ex x p - P.ex x P.p₀)
  rw [← h0, hq p]
  abel

omit F in
theorem qx_base_near (x : P.g.X) :
    ‖P.qx x P.p₀ - P.V (P.g.index x)‖ ≤ P.τ * (1 + 4 * (K.B * K.S)) := by
  rw [P.qx_base]
  exact P.q_near P.z x

/-- Two folded spins of one block differ to order one. -/
theorem qx_diff_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d, ∀ x x' : P.g.X,
    P.g.index x' = P.g.index x →
    P.Q.Bd (P.g.index x) 4 (fun p => P.qx x p - P.qx x' p) 1 C 0 := by
  obtain ⟨Cq, hCq, hq⟩ := qx_sub_bd F
  have hB : 0 ≤ K.B := K.B_pos.le
  have hS : 0 ≤ K.S := zero_le_one.trans K.S_pos
  refine ⟨Cq + Cq + 2 * (1 + 4 * (K.B * K.S)), by positivity, fun P x x' hx => ?_⟩
  have h1 := hq P x
  have h2 := hq P x'
  rw [hx] at h2
  have h3 : P.Q.Bd (P.g.index x) 4 (fun _ => P.qx x P.p₀ - P.qx x' P.p₀) 1
      (2 * (1 + 4 * (K.B * K.S))) 0 := by
    refine JetData.Bd.const (by positivity) ?_
    change ‖P.qx x P.p₀ - P.qx x' P.p₀‖ ≤ 2 * (1 + 4 * (K.B * K.S)) * P.τ ^ (1 : ℤ)
    have a := P.qx_base_near x
    have b := P.qx_base_near x'
    rw [hx, norm_sub_rev] at b
    have c := norm_sub_le_norm_sub_add_norm_sub (P.qx x P.p₀)
      (P.V (P.g.index x) : Amb (d+1)) (P.qx x' P.p₀)
    rw [zpow_one]
    linarith
  refine ((h1.sub h2).add h3).congr fun p _ => ?_
  abel_nf

/-- The folded spin differs from the field of its block to order one. -/
theorem qx_V_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Pt K d, ∀ x : P.g.X,
    P.Q.Bd (P.g.index x) 4 (fun p => P.qx x p - P.Vh (P.g.index x) p) 1 C 0 := by
  obtain ⟨Cq, hCq, hq⟩ := qx_sub_bd F
  obtain ⟨CV, hCV, hV⟩ := Vh_sub_bd F
  have hB : 0 ≤ K.B := K.B_pos.le
  have hS : 0 ≤ K.S := zero_le_one.trans K.S_pos
  refine ⟨Cq + CV + (1 + 4 * (K.B * K.S)), by positivity, fun P x => ?_⟩
  have h3 : P.Q.Bd (P.g.index x) 4 (fun _ => P.qx x P.p₀ - P.Vh (P.g.index x) P.p₀) 1
      (1 + 4 * (K.B * K.S)) 0 := by
    refine JetData.Bd.const (by positivity) ?_
    change ‖P.qx x P.p₀ - P.Vh (P.g.index x) P.p₀‖ ≤ (1 + 4 * (K.B * K.S)) * P.τ ^ (1 : ℤ)
    rw [P.Vh_base, zpow_one, mul_comm]
    exact P.qx_base_near x
  refine (((hq P x).sub (hV P (P.g.index x))).add h3).congr fun p _ => ?_
  abel_nf

end Pt

end SigmaModel.ConditionalTaylor
