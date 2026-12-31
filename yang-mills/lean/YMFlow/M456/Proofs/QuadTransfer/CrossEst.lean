module

public import YMFlow.M456.Proofs.QuadTransfer.Cross
import YMFlow.Lib.LatticeSym.XR1
import YMFlow.Lib.Misc.XR2

/-!
# l.quadtransfer: the cross term, the transfer of moments

`|E_μ[α⟨∂F̃, ∂Φ_R⟩] - E_G⟨𝔣A, 𝔮A⟩|` is bounded term by term (`close_cross`): in
`ζ_a S_y Γ'(a,x)` the factor `Γ'` is replaced by its flat value `Γ'₀` (Hölder `(6,6,3)` and `(2,2,1)` with the
`L³` bound of `Γ' - Γ'₀`), and `E_μ[ζ_a S_y]` by `E_G[γ_a (𝒲₀A)_y]` (the pair moments, `abs_moment_lists_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow.Lib.Misc (boxLinks mem_boxLinks)

open YMFlow YMFlow.Lib.Haar YMFlow.M456

variable {N : ℕ}

/-- Two finite expectations at distance at most `c`. -/
def Close {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω) (P : Measure Ω')
    (F : Ω → ℝ) (G : Ω' → ℝ) (c : ℝ) : Prop :=
  Integrable F μ ∧ Integrable G P ∧ |∫ x, F x ∂μ - ∫ y, G y ∂P| ≤ c

section Close

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {P : Measure Ω'}

theorem Close.sum {β : Type} (s : Finset β) {F : β → Ω → ℝ} {G : β → Ω' → ℝ} {c : β → ℝ}
    (h : ∀ i ∈ s, Close μ P (F i) (G i) (c i)) :
    Close μ P (fun x => ∑ i ∈ s, F i x) (fun y => ∑ i ∈ s, G i y) (∑ i ∈ s, c i) := by
  refine ⟨integrable_finsetSum s fun i hi => (h i hi).1, integrable_finsetSum s fun i hi => (h i hi).2.1, ?_⟩
  rw [integral_finsetSum s fun i hi => (h i hi).1, integral_finsetSum s fun i hi => (h i hi).2.1,
    ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).2.2)

theorem Close.congr {F F' : Ω → ℝ} {G G' : Ω' → ℝ} {c c' : ℝ} (h : Close μ P F G c)
    (hF : ∀ x, F x = F' x) (hG : ∀ y, G y = G' y) (hc : c ≤ c') : Close μ P F' G' c' := by
  have e1 : F = F' := funext hF
  have e2 : G = G' := funext hG
  subst e1 e2
  exact ⟨h.1, h.2.1, h.2.2.trans hc⟩

theorem LpLe.list_sum {p : ENNReal} (hp : 1 ≤ p) {β : Type} (l : List β) {F : β → Ω → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ s ∈ l, LpLe μ p (F s) B) :
    LpLe μ p (fun x => (l.map fun s => F s x).sum) (l.length * B) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul]
    exact ⟨aestronglyMeasurable_const, by simp⟩
  | cons s l ih =>
    have := LpLe.add hp (h s (by simp)) (ih fun t ht => h t (by simp [ht])) hB (by positivity)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    refine LpLe.mono_bound this (le_of_eq ?_)
    push_cast; ring

end Close

/-- `S_y = Σ_s ε_s ζ_{p_s,b}`, `y = (f, b)`. -/
def sv {L : ℕ+} (α : ℝ) (R : ℕ) (f : Link ℤ) (b : LieIdx N) (U : Field (Torus L) (SU N)) : ℝ :=
  ((stepsOf f).map fun s => (s.2 : ℝ) * zv α R s.1 b U).sum

theorem lpLe_zv {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {μ : Measure (Field (Torus L) (SU N))} {α C : ℝ}
    {q : Plaq ℤ} (hq : PlaqWithin (InCube 0 R) q) (a : LieIdx N)
    (h : LpLe μ 6 (fun U => ‖rootedPlaq α (0 : Pt (Torus L)) R U (plaqAt 0 q)‖) C) :
    LpLe μ 6 (zv α R q a) C := by
  have hc : Continuous (zv (N := N) (L := L) α R q a) := by
    have : zv (N := N) (L := L) α R q a =
        fun U => Real.sqrt α * Fpxi (0 : Pt (Torus L)) R (plaqAt 0 q) (lieBasis N a) U :=
      funext fun U => zv_eq α R q a U
    rw [this]
    exact continuous_const.mul (YMFlow.Lib.Haar.IsSmooth.continuous (isSmooth_fpxi hL hq _))
  refine Lib.Misc.lpLe_of_le h hc.aestronglyMeasurable fun U => ?_
  rw [abs_norm, zv]
  have := abs_real_inner_le_norm (rootedPlaq α (0 : Pt (Torus L)) R U (plaqAt 0 q)) (lieBasis N a)
  rwa [(lieBasis N).orthonormal.1 a, mul_one] at this

theorem lpLe_sv {L : ℕ+} {R : ℕ} {μ : Measure (Field (Torus L) (SU N))} {α Bz : ℝ} (hBz : 0 ≤ Bz)
    (hζ : ∀ (q : Plaq ℤ) (a : LieIdx N), PlaqWithin (InCube 0 R) q → LpLe μ 6 (zv α R q a) Bz)
    {f : Link ℤ} (hf : InBox R f) (b : LieIdx N) : LpLe μ 6 (sv α R f b) (4 * R * Bz) := by
  have hs : ∀ s ∈ stepsOf f, LpLe μ 6 (fun U => (s.2 : ℝ) * zv α R s.1 b U) Bz := fun s hs => by
    have := Lib.Misc.lpLe_const_mul (hζ s.1 b (plaqWithin_of_mem hf hs)) (s.2 : ℝ)
    refine LpLe.mono_bound this (le_of_eq ?_)
    rcases rootSteps_sign _ _ _ s hs with h | h <;> simp [h]
  have h := LpLe.list_sum (μ := μ) (p := 6) (by norm_num) (stepsOf f)
    (F := fun s U => (s.2 : ℝ) * zv α R s.1 b U) hBz hs
  refine LpLe.mono_bound h (mul_le_mul_of_nonneg_right ?_ hBz)
  have h1 := Lib.LatticeSym.length_rootSteps_le (∑ k, (f.1 k).natAbs) f.1 f.2
  have h2 := Lib.LatticeSym.sum_natAbs_le hf
  exact_mod_cast h1.trans h2

/-- `|Γ'₀| ≤ |box| |basis| 64R`. -/
theorem abs_mgram0_le {R : ℕ} (p : Plaq ℤ) (a : LieIdx N) {x : Link ℤ × LieIdx N} (hx : InBox R x.1) :
    |mgram0 R p a x| ≤ (boxLinks R).card * (Fintype.card (LieIdx N) * (64 * R)) := by
  have hterm : ∀ e ∈ boxLinks R, ∀ a' : LieIdx N,
      |(curlTest p e * (if a' = a then (1 : ℝ) else 0)) * (wco x e * (if a' = x.2 then (1 : ℝ) else 0))| ≤
        64 * R := fun e _ a' => by
    have h1 := YMFlow.Lib.Torus.abs_curlTest_le p e
    have h2 := abs_wco_le hx e
    have hd1 : |(if a' = a then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    have hd2 : |(if a' = x.2 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    rw [abs_mul, abs_mul, abs_mul]
    calc |curlTest p e| * |(if a' = a then (1 : ℝ) else 0)| * (|wco x e| * |(if a' = x.2 then (1 : ℝ) else 0)|)
        ≤ 4 * 1 * (16 * R * 1) := by gcongr
      _ = 64 * R := by ring
  rw [mgram0]
  calc _ ≤ ∑ e ∈ boxLinks R, |∑ a' : LieIdx N, (curlTest p e * (if a' = a then (1 : ℝ) else 0)) *
          (wco x e * (if a' = x.2 then (1 : ℝ) else 0))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ boxLinks R, ∑ _a' : LieIdx N, (64 * R : ℝ) := Finset.sum_le_sum fun e he =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a' _ => hterm e he a')
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **One term of the cross term.** -/
theorem close_term (hT : Sixth.TreeClaims N) {L : ℕ+} {R : ℕ}
    {μ : Measure (Field (Torus L) (SU N))} [IsProbabilityMeasure μ] {Ω₀ : Type} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {A : Ω₀ → Field ℤ (Lie N)} {α E Bz BΓ : ℝ} (hBz : 0 ≤ Bz) (hBΓ : 0 ≤ BΓ) (hE : 0 ≤ E)
    (hM : PairMom μ P A α R E)
    (hζ : ∀ (q : Plaq ℤ) (a : LieIdx N), PlaqWithin (InCube 0 R) q → LpLe μ 6 (zv α R q a) Bz)
    (hΓ : ∀ (q : Plaq ℤ) (a : LieIdx N) (x : Link ℤ × LieIdx N), PlaqWithin (InCube 0 R) q → InBox R x.1 →
      LpLe μ 3 (fun U => mgram L R q a x U - mgram0 R q a x) BΓ)
    {p : Plaq ℤ} (hp : PlaqWithin (InCube 0 R) p) (a : LieIdx N) (x : Link ℤ × LieIdx N) (hx : InBox R x.1)
    {f : Link ℤ} (hf : InBox R f) (b : LieIdx N) (c : ℝ) :
    Close μ P (fun U => c * (zv α R p a U * sv α R f b U) * mgram L R p a x U)
      (fun ω => c * (gv p a (A ω) * gw R f b (A ω)) * mgram0 R p a x)
      (|c| * (Bz * (4 * R * Bz) * BΓ +
        (boxLinks R).card * (Fintype.card (LieIdx N) * (64 * R)) * (4 * R * E))) := by
  have hZS : LpLe μ 3 (fun U => zv α R p a U * sv α R f b U) (Bz * (4 * R * Bz)) :=
    LpLe.mul (p := 6) (q := 6) (r := 3) (hζ p a hp) (lpLe_sv hBz hζ hf b) hBz
  have hD : LpLe μ 1 (fun U => zv α R p a U * sv α R f b U * (mgram L R p a x U - mgram0 R p a x))
      (Bz * (4 * R * Bz) * BΓ) :=
    LpLe.mul (p := 2) (q := 2) (r := 1) (LpLe.mono_exp hZS (by norm_num)) (LpLe.mono_exp (hΓ p a x hp hx) (by norm_num))
      (by positivity)
  have hI : Integrable (fun U => zv α R p a U * sv α R f b U) μ := LpLe.integrable (LpLe.mono_exp hZS (by norm_num))
  have hmom := abs_moment_lists_le hM [(p, 1)] (stepsOf f) (by simp [hp])
    (fun s hs => ⟨plaqWithin_of_mem hf hs, rootSteps_sign _ _ _ s hs⟩) a b
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_mul, add_zero,
    List.length_cons, List.length_nil, zero_add, Nat.cast_one] at hmom
  have hgw : ∀ ω, gw R f b (A ω) = ((stepsOf f).map fun s => (s.2 : ℝ) * gv s.1 b (A ω)).sum :=
    fun ω => gw_eq hT hf b (A ω)
  set G0 := mgram0 R p a x with hG0
  have hG : Integrable (fun ω => gv p a (A ω) * gw R f b (A ω)) P :=
    hmom.2.1.congr (Filter.Eventually.of_forall fun ω => by simp only [hgw])
  have hlen : ((stepsOf f).length : ℝ) ≤ 4 * R := by
    have h1 := Lib.LatticeSym.length_rootSteps_le (∑ k, (f.1 k).natAbs) f.1 f.2
    have h2 := Lib.LatticeSym.sum_natAbs_le hf
    exact_mod_cast h1.trans h2
  have hX : |∫ U, zv α R p a U * sv α R f b U ∂μ - ∫ ω, gv p a (A ω) * gw R f b (A ω) ∂P| ≤ 4 * R * E := by
    have e : ∫ ω, gv p a (A ω) * gw R f b (A ω) ∂P =
        ∫ ω, gv p a (A ω) * ((stepsOf f).map fun s => (s.2 : ℝ) * gv s.1 b (A ω)).sum ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only [hgw])
    rw [e]
    exact hmom.2.2.trans (mul_le_mul_of_nonneg_right hlen hE)
  have hY := Lib.Misc.lpLe_abs_integral_le hD (by positivity)
  have e1 : ∫ U, c * (zv α R p a U * sv α R f b U) * mgram L R p a x U ∂μ =
      c * (G0 * ∫ U, zv α R p a U * sv α R f b U ∂μ +
        ∫ U, zv α R p a U * sv α R f b U * (mgram L R p a x U - G0) ∂μ) := by
    rw [← integral_const_mul G0, (integral_add (hI.const_mul G0) (LpLe.integrable hD)).symm, ← integral_const_mul c]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by ring)
  have e2 : ∫ ω, c * (gv p a (A ω) * gw R f b (A ω)) * G0 ∂P =
      c * G0 * ∫ ω, gv p a (A ω) * gw R f b (A ω) ∂P := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
  refine ⟨((hI.const_mul G0).add (LpLe.integrable hD) |>.const_mul c).congr
    (Filter.Eventually.of_forall fun U => by simp only [Pi.add_apply]; ring), (hG.const_mul c |>.mul_const G0), ?_⟩
  rw [e1, e2]
  have hG0b := abs_mgram0_le (N := N) p a hx
  calc |c * (G0 * ∫ U, zv α R p a U * sv α R f b U ∂μ +
          ∫ U, zv α R p a U * sv α R f b U * (mgram L R p a x U - G0) ∂μ) -
        c * G0 * ∫ ω, gv p a (A ω) * gw R f b (A ω) ∂P|
      = |c| * |G0 * (∫ U, zv α R p a U * sv α R f b U ∂μ - ∫ ω, gv p a (A ω) * gw R f b (A ω) ∂P) +
          ∫ U, zv α R p a U * sv α R f b U * (mgram L R p a x U - G0) ∂μ| := by
        rw [← abs_mul]; congr 1; ring
    _ ≤ |c| * (|G0| * |∫ U, zv α R p a U * sv α R f b U ∂μ - ∫ ω, gv p a (A ω) * gw R f b (A ω) ∂P| +
          |∫ U, zv α R p a U * sv α R f b U * (mgram L R p a x U - G0) ∂μ|) := by
        gcongr
        exact (abs_add_le _ _).trans (by rw [abs_mul])
    _ ≤ |c| * ((boxLinks R).card * (Fintype.card (LieIdx N) * (64 * R)) * (4 * R * E) +
          Bz * (4 * R * Bz) * BΓ) := by
        gcongr
    _ = _ := by ring

/-- **The cross term:** `|E_μ[α⟨∂F̃, ∂Φ_R⟩] - E_G⟨𝔣A, 𝔮A⟩| ≤ Σ |𝔪| (...)`. -/
theorem close_cross (hT : Sixth.TreeClaims N) {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ))
    {μ : Measure (Field (Torus L) (SU N))} [IsProbabilityMeasure μ] {Ω₀ : Type} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {A : Ω₀ → Field ℤ (Lie N)} {α E Bz BΓ M : ℝ} (hα : 0 ≤ α) (hBz : 0 ≤ Bz)
    (hBΓ : 0 ≤ BΓ) (hE : 0 ≤ E) (hM : PairMom μ P A α R E)
    (hζ : ∀ (q : Plaq ℤ) (a : LieIdx N), PlaqWithin (InCube 0 R) q → LpLe μ 6 (zv α R q a) Bz)
    (hΓ : ∀ (q : Plaq ℤ) (a : LieIdx N) (x : Link ℤ × LieIdx N), PlaqWithin (InCube 0 R) q → InBox R x.1 →
      LpLe μ 3 (fun U => mgram L R q a x U - mgram0 R q a x) BΓ)
    {p : Plaq ℤ} (hp : PlaqWithin (InCube 0 R) p) {m : LMat N} (hm : m.IsSymm) (hms : m.SupportedIn R)
    (hmM : ∀ x y, |m x y| ≤ M) :
    Close μ P (fun U => α * ∑ c, vD (ftil L R p) c U * vD (Phi L R m) c U)
      (fun ω => vecInner (lmatApply (flatHess p) (A ω)) (lmatApply (W0conj m) (A ω)))
      (((Fintype.card (LieIdx N) : ℝ) * (boxLinks R).card) ^ 2 * Fintype.card (LieIdx N) *
        (M * (Bz * (4 * R * Bz) * BΓ +
          (boxLinks R).card * (Fintype.card (LieIdx N) * (64 * R)) * (4 * R * E)))) := by
  have h := Close.sum Finset.univ fun a _ => Close.sum (boxLinks R) fun e he =>
    Close.sum Finset.univ fun a1 _ => Close.sum (boxLinks R) fun f hf => Close.sum Finset.univ fun b _ =>
      close_term hT hBz hBΓ hE hM hζ hΓ hp a (e, a1) (mem_boxLinks.1 he) (mem_boxLinks.1 hf) b (m (e, a1) (f, b))
  refine Close.congr h (fun U => (cross_eq hL hp hm hα U).symm)
    (fun ω => (vecInner_cross_eq hT hp hms (A ω)).symm) ?_
  set K := Bz * (4 * R * Bz) * BΓ + (boxLinks R).card * (Fintype.card (LieIdx N) * (64 * R)) * (4 * R * E)
  have hK : 0 ≤ K := by positivity
  calc _ ≤ ∑ _a : LieIdx N, ∑ _e ∈ boxLinks R, ∑ _a1 : LieIdx N, ∑ _f ∈ boxLinks R, ∑ _b : LieIdx N, M * K := by
        gcongr with a _ e _ a1 _ f _ b _
        exact hmM _ _
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end YMFlow.M456.Proofs.QuadTransfer
