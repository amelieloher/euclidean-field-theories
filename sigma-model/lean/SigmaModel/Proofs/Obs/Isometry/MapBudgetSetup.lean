module

public import SigmaModel.Proofs.Obs.Isometry.MapBudgets

/-!
# Uniform elementary budgets for the maps of L1005 (Isometry).
-/

public section
namespace SigmaModel.ObsIsometry

open ObsFold ObsEdgeLift

theorem finite_row_budget {I X Y : Type} [Fintype I]
    {K : I × X → Y → ℝ} {d : X → Y → ℝ} {a r c : ℝ}
    (h : ∀ i, KernelLe d a (fun x y => K (i, x) y) r c) :
    KernelLe (fun p y => d p.2 y) a K r ((Fintype.card I : ℝ) * c) := by
  constructor
  · intro p
    exact (h p.1).1 p.2
  · intro y
    let f (p : I × X) := Real.exp (a * d p.2 y) * ‖K p y‖
    have hf : Summable f :=
      (summable_prod_of_nonneg (fun p => by dsimp [f]; positivity)).mpr
        ⟨fun i => ((h i).2 y).1, Summable.of_finite⟩
    refine ⟨hf, ?_⟩
    rw [hf.tsum_prod, tsum_fintype]
    exact (Finset.sum_le_sum fun i _ => ((h i).2 y).2).trans_eq (by simp)

theorem tall_budget {E : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (x : Lattice → ℂ) {a M c₀ : ℝ} (hc₀ : c₀ ≤ 1) (hM : 1 ≤ M)
    (hE : KernelLe (fun e f => ‖x e.1 - x f.1‖) a E M M) :
    KernelLe (fun (ρ : RowOf Lattice) f => ‖x (rowSite ρ) - x f.1‖) a
      (tall c₀ E) M (2 * M) := by
  have hs : √c₀ ≤ 1 := Real.sqrt_le_one.mpr hc₀
  have h₀ := ObsEnergy.kernel_scale (Real.sqrt_nonneg c₀)
    (identity_bound (fun e : EdgeOf Lattice => x e.1) a)
  have hl : √c₀ * 1 ≤ M := by simpa using hs.trans hM
  have h (i : Fin 2) : KernelLe (fun e f : EdgeOf Lattice => ‖x e.1 - x f.1‖)
      a (fun e f => tall c₀ E (i, e) f) M M := by
    by_cases hi : i = 0
    · simpa only [tall, hi, ite_true] using ObsEnergy.kernel_mono h₀ hl hl
    · simpa only [tall, hi, ite_false] using hE
  have he := finite_row_budget h
  simpa only [Fintype.card_fin, Nat.cast_ofNat, rowSite] using he

private theorem uniform_root_budgets {A : ℕ → ℝ} {F : FormClass}
    {p : PreliminaryFamily F} {a B lam : ℝ} {q : CorrectedFamily p lam}
    (R : RootFamily q) {r M : ℝ}
    {M₀ : ℝ} (hr : 0 < r) (hrR : r ≤ R.c)
    (hM₁ : 1 ≤ M₀) (hM₂ : R.B ≤ M₀) (hM_m : M₀ ≤ M) (hM_at : 2*M₀ ≤ M)
    (first : Bool) (s : StepInput A p a B) (hfirst : first = true → s.κ = laplaceForm) :
    KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)) r
      (edgeKer (inputRoot R first s)) M M ∧
    KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)) r
      (edgeKer (R.root s.κ')) M M ∧
    KernelLe (fun ρ e => ‖finePlace s.g (rowSite ρ)-finePlace s.g e.1‖) r
      (fineTall R first s) M M ∧
    KernelLe (fun ρ e => ‖coarsePlace s.g (rowSite ρ)-coarsePlace s.g e.1‖) r
      (coarseTall R s) M M := by
  let g := s.g
  have hside₁ : (1 : ℝ) ≤ g.side := by exact_mod_cast s.grid.lawful.side_pos
  let x := finePlace g
  let y := coarsePlace g
  have hE := kernel_bound (dist_mono (input_root_data R first s hfirst).bound hrR hM₂)
  have hE' := kernel_bound (dist_mono (R.data _ s.form').bound hrR hM₂)
  have he : KernelLe (fun e f : EdgeOf Lattice => ‖x e.1 - x f.1‖) r
      (edgeKer (inputRoot R first s)) M₀ M₀ := by
    apply cost_weaken hE
    intro e f
    change r * ‖finePlace g e.1 - finePlace g f.1‖ ≤ _
    rw [finePlace_dist s.grid.lawful]
    exact mul_le_mul_of_nonneg_left (div_le_self (Real.sqrt_nonneg _) hside₁) hr.le
  have hyy' : (fun (e f : EdgeOf Lattice) => ‖y e.1 - y f.1‖) =
      (fun e f => euclNorm (e.1-f.1)) :=
    funext fun e => funext fun f => coarsePlace_dist s.grid.lawful e.1 f.1
  have he' : KernelLe (fun e f : EdgeOf Lattice => ‖y e.1 - y f.1‖) r
      (edgeKer (R.root s.κ')) M₀ M₀ := by
    rw [hyy']
    exact hE'
  have hAt := tall_budget x R.c₀_lt.le hM₁ he
  have hAt' := tall_budget y R.c₀_lt.le hM₁ he'
  exact ⟨ObsEnergy.kernel_mono hE hM_m hM_m, ObsEnergy.kernel_mono hE' hM_m hM_m,
    ObsEnergy.kernel_mono hAt hM_m hM_at, ObsEnergy.kernel_mono hAt' hM_m hM_at⟩

private theorem uniform_inv_budgets {A : ℕ → ℝ} {F : FormClass}
    {p : PreliminaryFamily F} {a B lam : ℝ} (q : CorrectedFamily p lam)
    {r M N : ℝ} (hl : 0 ≤ lam) (hr : 0 < r) (hrp : r ≤ p.c) (hrq : r ≤ q.a)
    (hN : p.B + lam*(64*Real.exp (2*p.c)*p.B^2) ≤ N)
    (hM_N : N ≤ M) (hM_q : q.M ≤ M) (first : Bool) (s : StepInput A p a B) :
    KernelLe (fun e f => ‖finePlace s.g e.1-finePlace s.g f.1‖) r
      (fineInv (lam := lam) first s) M M ∧
    KernelLe (fun e f => ‖coarsePlace s.g e.1-coarsePlace s.g f.1‖) r
      (coarseInv (lam := lam) s) M M := by
  let g := s.g
  let x := finePlace g
  let y := coarsePlace g
  have hside₁ : (1:ℝ) ≤ g.side := by exact_mod_cast s.grid.lawful.side_pos
  have hyy' : (fun (e f : EdgeOf Lattice) => ‖y e.1 - y f.1‖) =
      (fun e f => euclNorm (e.1-f.1)) :=
    funext fun e => funext fun f => coarsePlace_dist s.grid.lawful e.1 f.1
  have hI : KernelLe (fun e f : EdgeOf Lattice => ‖x e.1 - x f.1‖) r
      (fineInv (lam := lam) first s) N N := by
    have h : (correctedInv (if first then 0 else lam) s.J).DistLe 0 p.c N := by
      cases first
      · exact dist_mono (correctedInv_bound p.c_pos.le hl (p.inverse _ s.form).1)
          le_rfl hN
      · have hh : 0 ≤ lam * (64 * Real.exp (2 * p.c) * p.B ^ 2) := by positivity
        simp only [ite_true, correctedInv, zero_smul, add_zero]
        exact dist_mono (p.inverse _ s.form).1 le_rfl ((le_add_of_nonneg_right hh).trans hN)
    apply cost_weaken (kernel_bound h)
    intro e f
    change r * ‖finePlace g e.1 - finePlace g f.1‖ ≤ _
    rw [finePlace_dist s.grid.lawful]
    exact (mul_le_mul_of_nonneg_left (div_le_self (Real.sqrt_nonneg _) hside₁) hr.le).trans
      (mul_le_mul_of_nonneg_right hrp (Real.sqrt_nonneg _))
  have hI' : KernelLe (fun e f : EdgeOf Lattice => ‖y e.1 - y f.1‖) r
      (coarseInv (lam := lam) s) q.M q.M := by
    rw [hyy']
    exact kernel_bound (dist_mono (q.inv_bound _ s.form') hrq le_rfl)
  exact ⟨ObsEnergy.kernel_mono hI hM_N hM_N, ObsEnergy.kernel_mono hI' hM_q hM_q⟩

private theorem uniform_edge_map_budget {A : ℕ → ℝ} {F : FormClass}
    {p : PreliminaryFamily F} {a B r M : ℝ} (hra : r ≤ a)
    (hB : 0 < B) (hM_B : 2*B ≤ M) (s : StepInput A p a B) :
    KernelLe (fun e f => ‖finePlace s.g e.1-coarsePlace s.g f.1‖) r
      s.T (M/s.g.side) (M*s.g.side) := by
  let g := s.g
  let x := finePlace g
  let y := coarsePlace g
  have hside : 0 < (g.side:ℝ) := by exact_mod_cast s.grid.lawful.side_pos
  have hT₀ := edgeMap_full (s.map_bound_narrow hra) [] (by simp)
  have hT : KernelLe (fun e f : EdgeOf Lattice => ‖x e.1 - y f.1‖) r s.T
      (B / g.side) (2 * (B * g.side)) := by
    have he : (fun e f : EdgeOf Lattice => s.T (e.1, e.2) f) = s.T := by
      funext e f; cases e; rfl
    have hd : (fun e f : EdgeOf Lattice => ‖x e.1 - y f.1‖) =
        (fun e f => s.g.centreDist e.1 f.1 / s.g.side) :=
      funext fun e => funext fun f => mixedPlace_dist s.grid.lawful e.1 f.1
    rw [hd]
    simpa only [latticeDiff, List.length_nil, Nat.add_zero, pow_one, he] using hT₀
  exact ObsEnergy.kernel_mono hT
    (div_le_div_of_nonneg_right (by linarith) hside.le)
    (by nlinarith only [mul_le_mul_of_nonneg_right hM_B hside.le])

private theorem uniform_coarse_budgets {A : ℕ → ℝ} {F : FormClass}
    {p : PreliminaryFamily F} {a B lam : ℝ} (d : DefectFamily A p a B)
    {bS MS r M : ℝ} (hMS : 0 < MS) (hr : 0 < r) (hrp : r ≤ p.c) (hrS : r ≤ bS)
    (hM_D : 4*Real.exp r ≤ M) (hM_F : 4*Real.exp r*MS*p.B ≤ M)
    (first : Bool) (s : StepInput A p a B)
    (hS : FormDistLe (scalarRoot (d.a₂ lam first s)) 0 bS MS) :
    KernelLe (fun e Y => ‖coarsePlace s.g e.1-coarsePlace s.g Y‖) r
      (gradKer unitStep) M M ∧
    KernelLe (fun Y e => ‖coarsePlace s.g Y-coarsePlace s.g e.1‖) r
      (plaquetteFactor (lam := lam) d first s) M M := by
  let y := coarsePlace s.g
  have hpB := p.B_pos
  have hyy : (fun (i j : Lattice) => ‖y i - y j‖) = (fun i j => euclNorm (i-j)) :=
    funext fun i => funext fun j => coarsePlace_dist s.grid.lawful i j
  have hyy' : (fun (e f : EdgeOf Lattice) => ‖y e.1 - y f.1‖) =
      (fun e f => euclNorm (e.1-f.1)) :=
    funext fun e => funext fun f => coarsePlace_dist s.grid.lawful e.1 f.1
  have hD : KernelLe (fun e Y => ‖y e.1 - y Y‖) r (gradKer unitStep)
      (2 * Real.exp r) (4 * Real.exp r) := by
    have hd : (fun (e : EdgeOf Lattice) Y => ‖y e.1 - y Y‖) =
        (fun e Y => Periods.plane.dist e.1 Y) :=
      funext fun e => funext fun Y => (coarsePlace_dist s.grid.lawful e.1 Y).trans
        ((plane_dist _ _).trans (euclNorm_sub_comm _ _)).symm
    rw [hd]
    exact ObsEnergy.grad_bound Periods.plane hr.le
  have hS' : KernelLe (fun Y Z => ‖y Y - y Z‖) r
      (convKer (scalarRoot (d.a₂ lam first s))) MS MS := by
    rw [hyy]
    exact scalar_kernel_bound (form_dist_mono hS hrS le_rfl)
  have hC : KernelLe (fun Y e => ‖y Y - y e.1‖) r curlKer
      (4 * Real.exp r) (2 * Real.exp r) := by
    have hd : (fun Y (e : EdgeOf Lattice) => ‖y Y - y e.1‖) = (fun Y e => euclNorm (Y-e.1)) :=
      funext fun Y => funext fun e => coarsePlace_dist s.grid.lawful Y e.1
    rw [hd]
    exact curl_bound r hr.le
  have hJ : KernelLe (fun e f : EdgeOf Lattice => ‖y e.1 - y f.1‖) r
      (edgeKer s.J') p.B p.B := by
    rw [hyy']
    exact kernel_bound (dist_mono (p.inverse _ s.form').1 hrp le_rfl)
  have hCJ : KernelLe (fun i (e : EdgeOf Lattice) => ‖y i-y e.1‖) r
      (kerMul curlKer (edgeKer s.J')) (4*Real.exp r*p.B) (2*Real.exp r*p.B) :=
    position_mul y (fun e : EdgeOf Lattice => y e.1) (fun e : EdgeOf Lattice => y e.1)
      hr.le (by positivity) (by positivity) hpB.le hpB.le hC hJ
  have hF : KernelLe (fun i (e : EdgeOf Lattice) => ‖y i-y e.1‖) r
      (plaquetteFactor (lam := lam) d first s)
      (MS*(4*Real.exp r*p.B)) (MS*(2*Real.exp r*p.B)) := by
    unfold plaquetteFactor
    exact position_mul y y (fun e : EdgeOf Lattice => y e.1) hr.le hMS.le hMS.le
      (by positivity) (by positivity) hS' hCJ
  have hF₁ : MS*(4*Real.exp r*p.B) ≤ M := by
    calc
      _ = 4*Real.exp r*MS*p.B := by ring
      _ ≤ M := hM_F
  have hF₂ : MS*(2*Real.exp r*p.B) ≤ M := by
    have he : 0 ≤ Real.exp r * MS * p.B := by positivity
    calc
      _ = 2*(Real.exp r * MS * p.B) := by ring
      _ ≤ 4*(Real.exp r * MS * p.B) := by linarith
      _ = 4*Real.exp r*MS*p.B := by ring
      _ ≤ M := hM_F
  exact ⟨ObsEnergy.kernel_mono hD (by linarith [Real.exp_pos r]) hM_D,
    ObsEnergy.kernel_mono hF hF₁ hF₂⟩

private theorem uniform_map_budget_at {A : ℕ → ℝ} {F : FormClass}
    {p : PreliminaryFamily F} {a B lam : ℝ} (d : DefectFamily A p a B)
    {q : CorrectedFamily p lam} (R : RootFamily q) (hB : 0 < B) (hl : 0 ≤ lam)
    {bS MS r M M₀ N : ℝ} (hMS : 0 < MS) (hr : 0 < r) (hM : 0 < M)
    (hra : r ≤ a) (hrp : r ≤ p.c) (hrq : r ≤ q.a) (hrR : r ≤ R.c) (hrS : r ≤ bS)
    (hM₁ : 1 ≤ M₀) (hM₂ : R.B ≤ M₀) (hM_m : M₀ ≤ M) (hM_at : 2*M₀ ≤ M)
    (hN : p.B + lam*(64*Real.exp (2*p.c)*p.B^2) ≤ N)
    (hM_N : N ≤ M) (hM_q : q.M ≤ M) (hM_B : 2*B ≤ M)
    (hM_D : 4*Real.exp r ≤ M) (hM_F : 4*Real.exp r*MS*p.B ≤ M)
    (first : Bool) (s : StepInput A p a B) (hfirst : first = true → s.κ = laplaceForm)
    (hS : FormDistLe (scalarRoot (d.a₂ lam first s)) 0 bS MS) :
    MapBudgetData d R first s r M := by
  obtain ⟨hE,hE',hA,hA'⟩ :=
    uniform_root_budgets R hr hrR hM₁ hM₂ hM_m hM_at first s hfirst
  obtain ⟨hI,hI'⟩ := uniform_inv_budgets q hl hr hrp hrq hN hM_N hM_q first s
  have hT := uniform_edge_map_budget hra hB hM_B s
  obtain ⟨hD,hF⟩ := uniform_coarse_budgets (lam := lam) d hMS hr hrp hrS hM_D hM_F first s hS
  exact ⟨hr,hM,hE,hE',hA,hA',hI,hI',hT,hD,hF⟩

/-- The rate and elementary map budget can be chosen before a step. -/
theorem uniform_map_budget {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F}
    {a B lam : ℝ} (d : DefectFamily A p a B) {q : CorrectedFamily p lam}
    (R : RootFamily q) (ha : 0 < a) (hB : 0 < B) (hl : 0 ≤ lam)
    {bS MS : ℝ} (hbS : 0 < bS) (hMS : 0 < MS) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ r ≤ a ∧ r ≤ p.c ∧ r ≤ q.a ∧ r ≤ R.c ∧ r ≤ bS ∧
      ∀ (first : Bool) (s : StepInput A p a B)
        (_hfirst : first = true → s.κ = laplaceForm),
        FormDistLe (scalarRoot (d.a₂ lam first s)) 0 bS MS →
        MapBudgetData d R first s r M := by
  let r := min a (min p.c (min q.a (min R.c bS)))
  have hr : 0 < r := lt_min ha (lt_min p.c_pos (lt_min q.a_pos (lt_min R.c_pos hbS)))
  have hra : r ≤ a := min_le_left _ _
  have hrp : r ≤ p.c := (min_le_right _ _).trans (min_le_left _ _)
  have hrq : r ≤ q.a := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrR : r ≤ R.c := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hrS : r ≤ bS := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  let M₀ := 1 + R.B
  let N := p.B + lam * (64 * Real.exp (2 * p.c) * p.B ^ 2)
  let M := 2 + 2 * M₀ + N + q.M + 2 * B + 4 * Real.exp r +
    4 * Real.exp r * MS * p.B
  have hRB := R.B_pos
  have hpB := p.B_pos
  have hqM := q.M_pos
  have hM₀ : 0 < M₀ := by dsimp [M₀]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hM₁ : 1 ≤ M₀ := by dsimp [M₀]; linarith [R.B_pos]
  have hM₂ : R.B ≤ M₀ := by dsimp [M₀]; linarith
  have h₂ : 0 ≤ 4 * Real.exp r * MS * p.B := by positivity
  have h₃ : 0 ≤ 4 * Real.exp r := by positivity
  have hM_at : 2 * M₀ ≤ M := by dsimp [M]; linarith
  have hM_N : N ≤ M := by dsimp [M]; linarith
  have hM_q : q.M ≤ M := by dsimp [M]; linarith
  have hM_B : 2 * B ≤ M := by dsimp [M]; linarith
  have hM_D : 4 * Real.exp r ≤ M := by dsimp [M]; linarith
  have hM_F : 4 * Real.exp r * MS * p.B ≤ M := by dsimp [M]; linarith
  have hM_m : M₀ ≤ M := by linarith
  refine ⟨r, M, hr, hM, hra, hrp, hrq, hrR, hrS, ?_⟩
  intro first s hfirst hS
  exact uniform_map_budget_at d R hB hl hMS hr hM hra hrp hrq hrR hrS hM₁ hM₂ hM_m
    hM_at le_rfl hM_N hM_q hM_B hM_D hM_F first s hfirst hS

end SigmaModel.ObsIsometry
