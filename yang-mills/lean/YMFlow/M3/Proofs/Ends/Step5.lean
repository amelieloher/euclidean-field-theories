module

public import YMFlow.M3.Proofs.Ends.CutTerms
public import YMFlow.M3.Proofs.Ends.Lines

/-!
# l.ends, helper: Step 5, the change of the cutoff (B:616-648)

The sum over two nine-slot vertices with the weight `χ_R(slots) - χ_R(retained labels)` is `O(R⁻¹(1 + log R)^C)` (`wei_gd`): the terms of the first order by
l.twovertices (iii), those of the second order by (ii) and its exchanged form, the remainder by (i).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.M3.TwoVertices YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ} {b : ℕ} {χ : ℝ → ℝ} {X : Lie N} {V : (Fin 3 → JLab N) → T3} {L : (Fin 2 → JLab N) → T3}
  {ι : Link ℤ → JLink} {dR : SiteData (Link ℤ)} {rT : STyp → Prop} {F : ℝ → TKer N (Link ℤ) (Link ℤ)}

/-- The data of Step 5: the vertex, the kernel `Ξ`, the retained lines. -/
structure S5 (b : ℕ) (X : Lie N) (V : (Fin 3 → JLab N) → T3) (L : (Fin 2 → JLab N) → T3) (ι : Link ℤ → JLink) (dR : SiteData (Link ℤ)) (rT : STyp → Prop)
    (F : ℝ → TKer N (Link ℤ) (Link ℤ)) : Prop where
  hb : 0 < b
  hX : ‖X‖ = 1
  hV : Vx X (jointLinkSites b) V
  hL : Vx X (jointLinkSites b) L
  rV : Rt X V
  rL : Rt X L
  rep : Rep b L
  c0 : ∀ v, cell3 b V v 0 = 0
  ret : RetOk b ι dR rT
  lin : LineOk b X ι dR F

/-- The sum over the configurations of two nine-slot vertices. -/
@[expose] def tvS (b : ℕ) (X : Lie N) (V : (Fin 3 → JLab N) → T3) (L : (Fin 2 → JLab N) → T3) (ι : Link ℤ → JLink) (dR : SiteData (Link ℤ))
    (F : ℝ → TKer N (Link ℤ) (Link ℤ)) (R : ℝ) (w : (Fin 9 → JSlot N) → (Fin 9 → JSlot N) → ℝ) (p : (Fin 9 → JSlot N) × (Fin 9 → JSlot N)) : ℝ :=
  twoVertexSummand (k₁ := 6) (k₂ := 6) b (w9 V L) (w9 V L) (fun _ => lnK b X ι dR F R) w 2 p

/-- The sums converge absolutely and are errors of l.ends. -/
@[expose] def Gd (b : ℕ) (X : Lie N) (V : (Fin 3 → JLab N) → T3) (L : (Fin 2 → JLab N) → T3) (ι : Link ℤ → JLink) (dR : SiteData (Link ℤ))
    (F : ℝ → TKer N (Link ℤ) (Link ℤ)) (w : ℝ → (Fin 9 → JSlot N) → (Fin 9 → JSlot N) → ℝ) : Prop :=
  (∀ R : ℝ, 2 ≤ R → Summable (tvS b X V L ι dR F R (w R))) ∧ ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R → |∑' p, tvS b X V L ι dR F R (w R) p| ≤ errR C R

theorem tvS_add (R : ℝ) (w w' : (Fin 9 → JSlot N) → (Fin 9 → JSlot N) → ℝ) (p : (Fin 9 → JSlot N) × (Fin 9 → JSlot N)) :
    tvS b X V L ι dR F R (fun c₁ c₂ => w c₁ c₂ + w' c₁ c₂) p = tvS b X V L ι dR F R w p + tvS b X V L ι dR F R w' p := by
  show (if _ then (w p.1 p.2 + w' p.1 p.2) * _ else 0) = (if _ then w p.1 p.2 * _ else 0) + (if _ then w' p.1 p.2 * _ else 0)
  split_ifs
  · ring
  · ring

theorem tvS_ne {R : ℝ} {w : (Fin 9 → JSlot N) → (Fin 9 → JSlot N) → ℝ} {p : (Fin 9 → JSlot N) × (Fin 9 → JSlot N)} (h : tvS b X V L ι dR F R w p ≠ 0) :
    w p.1 p.2 ≠ 0 := fun q => h (by
  show (if _ then w p.1 p.2 * _ else 0) = 0
  rw [q, zero_mul, ite_self])

theorem Gd.add {w w' : ℝ → (Fin 9 → JSlot N) → (Fin 9 → JSlot N) → ℝ} (h : Gd b X V L ι dR F w) (h' : Gd b X V L ι dR F w') :
    Gd b X V L ι dR F fun R c₁ c₂ => w R c₁ c₂ + w' R c₁ c₂ := by
  refine ⟨fun R hR => ((h.1 R hR).add (h'.1 R hR)).congr fun p => (tvS_add R (w R) (w' R) p).symm, ?_⟩
  obtain ⟨C, hC⟩ := errR_add h.2 h'.2
  refine ⟨C, fun R hR => ?_⟩
  rw [tsum_congr (tvS_add R (w R) (w' R)), (h.1 R hR).tsum_add (h'.1 R hR)]
  exact hC R hR

theorem Gd.zero : Gd b X V L ι dR F fun _ _ _ => 0 := by
  have z : ∀ R p, tvS b X V L ι dR F R (fun _ _ => 0) p = 0 := fun R p => by
    by_contra q; exact tvS_ne q rfl
  refine ⟨fun R _ => (summable_zero).congr fun p => (z R p).symm, 0, fun R _ => ?_⟩
  rw [tsum_congr (z R), tsum_zero, abs_zero]
  unfold errR; simp

theorem Gd.sum {A : Type} (s : Finset A) {w : A → ℝ → (Fin 9 → JSlot N) → (Fin 9 → JSlot N) → ℝ} (h : ∀ a, Gd b X V L ι dR F (w a)) :
    Gd b X V L ι dR F fun R c₁ c₂ => ∑ a ∈ s, w a R c₁ c₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Gd.zero
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

/-- The bounds of l.twovertices as errors of l.ends. -/
theorem to_err {f g Ψ : ℝ → ℝ} {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hg : ∀ R, 2 ≤ R → g R * Ψ R = C₁ * R⁻¹ ^ 3)
    (h : ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R → |f R| ≤ C * g R * Ψ R * R⁻¹ ^ 2 * R⁻¹ ^ 2 * R⁻¹ ^ 2 * R ^ 8 * (1 + Real.log R) ^ C) : ∃ C, ∀ R, 2 ≤ R → |f R| ≤ errR C R := by
  obtain ⟨C, h⟩ := h
  refine ⟨|C| * C₁ + |C|, fun R hR => (h R hR).trans ?_⟩
  have hR0 : 0 < R := by linarith
  have hl := Lib.Taylor.one_le_one_add_log hR
  have e : C * g R * Ψ R * R⁻¹ ^ 2 * R⁻¹ ^ 2 * R⁻¹ ^ 2 * R ^ 8 * (1 + Real.log R) ^ C = C * C₁ * R⁻¹ * (1 + Real.log R) ^ C := by
    have : C * g R * Ψ R = C * (g R * Ψ R) := by ring
    rw [this, hg R hR]
    field_simp
  rw [e]
  have k1 : C * C₁ ≤ |C| * C₁ + |C| := by nlinarith [le_abs_self C, abs_nonneg C]
  have k2 : C ≤ |C| * C₁ + |C| := by nlinarith [le_abs_self C, abs_nonneg C]
  have k0 : 0 ≤ |C| * C₁ + |C| := by positivity
  unfold errR
  exact mul_le_mul (mul_le_mul_of_nonneg_right k1 (by positivity)) (Real.rpow_le_rpow_of_exponent_le hl k2) (Real.rpow_nonneg (by linarith) _) (by positivity)

/-! ## The factors -/

theorem dc9_shift : ShiftInv b (dc9 (N := N)) := fun _ _ => rfl

theorem mo9_shift (hb : 0 < b) (k : Dir) (u : Pt ℤ) (c : Fin 9 → JSlot N) : mo9 b k (shiftCfg b u c) = mo9 b k c := by
  have e : ∀ r, (jointSiteSites b).pos (shiftCfg b u c r).1 k = (jointSiteSites b).pos (c r).1 k + ptR u k := fun r =>
    congrFun ((sok_jointSite hb).pos u (c r).1) k
  unfold mo9
  simp only [e]
  ring

theorem pw8 {d : ℝ} : (1 + d) ^ (8 : ℝ) = (1 + d) ^ 8 := by rw [← Real.rpow_natCast]; norm_num

theorem eh_le (k : Dir) (c : Fin 9 → JSlot N) : |et b c k + 1 / 2 * mo9 b k c| ≤ 2 * cfgDist (k := 8) b c := by
  obtain ⟨h1, h2⟩ := abs_le.1 (et_k (b := b) c k)
  obtain ⟨h3, h4⟩ := abs_le.1 (mo_k (b := b) c k)
  rw [abs_le]; constructor <;> linarith

theorem dq1_le (k : Dir) (c : Fin 9 → JSlot N) : |dc9 c * q1 b k c| ≤ 4 * (1 + cfgDist (k := 8) b c) ^ 2 := by
  have d0 := cfgDist_nonneg (b := b) c
  unfold q1
  rw [abs_mul, abs_neg]
  refine (mul_le_mul (dc9_abs c) (eh_le k c) (abs_nonneg _) zero_le_one).trans ?_
  nlinarith

theorem dq2_le (k l : Dir) (c : Fin 9 → JSlot N) : |dc9 c * q2 b k l c| ≤ 4 * (1 + cfgDist (k := 8) b c) ^ 2 := by
  have d0 := cfgDist_nonneg (b := b) c
  unfold q2
  rw [abs_mul, abs_mul]
  refine (mul_le_mul (dc9_abs c) (mul_le_mul (eh_le k c) (mo_k c l) (abs_nonneg _) (by linarith)) (by positivity) zero_le_one).trans ?_
  nlinarith

/-- A product of a factor at one vertex and of a weight with the other one. -/
theorem prod_wt {A B d₁ d₂ Ψ : ℝ} {m n : ℕ} (hmn : m + n ≤ 8) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hΨ : 0 ≤ Ψ) (hA : |A| ≤ (1 + d₁) ^ m) (hB : |B| ≤ Ψ * (1 + d₂) ^ n) :
    |A * B| ≤ Ψ * (1 + max d₁ d₂) ^ (8 : ℝ) := by
  have m1 : 1 ≤ 1 + max d₁ d₂ := by linarith [le_max_left d₁ d₂]
  rw [pw8, abs_mul]
  calc _ ≤ (1 + d₁) ^ m * (Ψ * (1 + d₂) ^ n) := mul_le_mul hA hB (abs_nonneg _) (by positivity)
    _ ≤ (1 + max d₁ d₂) ^ m * (Ψ * (1 + max d₁ d₂) ^ n) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = Ψ * (1 + max d₁ d₂) ^ (m + n) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ m1 hmn) hΨ

theorem supp_of {R D : ℝ} {y : Dir → ℝ} (hD : 0 ≤ D) (h : R ≤ enorm4 y ∧ enorm4 y ≤ 2 * R) : R - 8 * (1 + D) ≤ enorm4 y ∧ enorm4 y ≤ 2 * R + 8 * (1 + D) :=
  ⟨by linarith [h.1], by linarith [h.2]⟩

end YMFlow.M3.Proofs.Ends
