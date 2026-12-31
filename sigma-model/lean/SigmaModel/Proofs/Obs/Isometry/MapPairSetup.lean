module

public import SigmaModel.Proofs.Obs.Isometry.MapComparison
public import SigmaModel.Proofs.Obs.Isometry.MapBudgetSetup

/-!
# Elementary Lipschitz budgets on a fixed side (Isometry, L6816–L6821).
-/

public section
namespace SigmaModel.ObsIsometry

open ObsFold

theorem tall_diff_budget {E E' : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (x : Lattice → ℂ) {a M c₀ : ℝ} (hM : 0 ≤ M)
    (h : KernelLe (fun e f => ‖x e.1 - x f.1‖) a (E-E') M M) :
    KernelLe (fun (ρ : RowOf Lattice) f => ‖x (rowSite ρ) - x f.1‖) a
      (tall c₀ E - tall c₀ E') M (2*M) := by
  have hh (i : Fin 2) : KernelLe (fun e f => ‖x e.1 - x f.1‖) a
      (fun e f => (tall c₀ E - tall c₀ E') (i,e) f) M M := by
    by_cases hi : i = 0
    · have he : (fun e f => (tall c₀ E - tall c₀ E') (i,e) f) = 0 := by
        funext e f; simp [tall, hi]
      rw [he]
      constructor <;> intro i <;> simp [hM]
    · change KernelLe _ _ (fun e f => E e f - E' e f) _ _ at h
      simpa only [Pi.sub_apply, tall, hi, ite_false] using h
  simpa only [Fintype.card_fin, Nat.cast_ofNat, rowSite] using finite_row_budget hh

private theorem plaquette_pair {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F}
    {a B lam : ℝ} (d : DefectFamily A p a B)
    {r bS b MS K M t : ℝ} (hr : 0 < r) (hM : 0 < M) (ht : 0 ≤ t)
    (hrp : r ≤ p.c) (hrS : r ≤ bS) (hrb : r ≤ b)
    (hMp : p.B ≤ M) (hMJ : 2*p.B^3 ≤ M) (hME : 4*Real.exp r ≤ M)
    (hMS' : MS ≤ M) (hMK : K ≤ M)
    (s s' : StepInput A p a B) (hκ' : FormDistLe s.κ' s'.κ' F.rate t)
    (hS : FormDistLe (scalarRoot (d.a₂ lam false s)) 0 bS MS)
    (hS' : FormDistLe (scalarRoot (d.a₂ lam false s')) 0 bS MS)
    (hSd : FormDistLe (scalarRoot (d.a₂ lam false s)) (scalarRoot (d.a₂ lam false s')) b (K*t)) :
    KernelPair (coarsePlace s.g) (fun e => coarsePlace s.g e.1) r t
      (plaquetteFactor (lam := lam) d false s) (plaquetteFactor (lam := lam) d false s')
      (M*(M*M)) (M*(M*M)) (M*(M*M)+M*(M*M+M*M)) (M*(M*M)+M*(M*M+M*M)) := by
  let y := coarsePlace s.g
  have hyy : (fun (e f : EdgeOf Lattice) => ‖y e.1-y f.1‖) =
      (fun e f => euclNorm (e.1-f.1)) :=
    funext fun e => funext fun f => coarsePlace_dist s.grid.lawful e.1 f.1
  have hmake {X Y : Type} {x : X → ℂ} {y : Y → ℂ} {J J' : X → Y → ℝ}
      (h : KernelLe (fun i j => ‖x i-y j‖) r J M M)
      (h' : KernelLe (fun i j => ‖x i-y j‖) r J' M M)
      (hd : KernelLe (fun i j => ‖x i-y j‖) r (J-J') (M*t) (M*t)) :
      KernelPair x y r t J J' M M M M :=
    ⟨hr.le, ht, hM.le, hM.le, hM.le, hM.le, h, h', hd⟩
  have hcoef {β β' : EdgeCoef} {k a' : ℝ} (h : β.DistLe β' a' (k*t))
      (hr' : r ≤ a') (hk : k ≤ M) :
      KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)) r
        (edgeKer β-edgeKer β') (M*t) (M*t) :=
    edgeKer_kernelLe (dist_mono h hr' (mul_le_mul_of_nonneg_right hk ht))
  have hJ : KernelPair (fun e => y e.1) (fun e => y e.1) r t
      (edgeKer s.J') (edgeKer s'.J') M M M M := by
    have hbase (u : StepInput A p a B) :
        KernelLe (fun e f => ‖y e.1-y f.1‖) r (edgeKer u.J') M M := by
      rw [hyy]
      exact kernel_bound (dist_mono (p.inverse _ u.form').1 hrp hMp)
    apply hmake (hbase s) (hbase s')
    rw [hyy]
    exact hcoef (p.J_diff s.form' s'.form' hκ') hrp hMJ
  have hcurl : KernelLe (fun Y e => ‖y Y-y e.1‖) r curlKer M M := by
    have he : (fun Y (e : EdgeOf Lattice) => ‖y Y-y e.1‖) = (fun Y e => euclNorm (Y-e.1)) :=
      funext fun Y => funext fun e => coarsePlace_dist s.grid.lawful Y e.1
    rw [he]
    exact ObsEnergy.kernel_mono (curl_bound r hr.le) hME (by linarith)
  have hC' := (KernelPair.const hr.le ht hM.le hM.le hcurl).weaken
    hr.le le_rfl le_rfl le_rfl hM.le hM.le
  have hscalar : KernelPair y y r t (convKer (scalarRoot (d.a₂ lam false s)))
      (convKer (scalarRoot (d.a₂ lam false s'))) M M M M := by
    have he : (fun i j => ‖y i-y j‖) = (fun i j => euclNorm (i-j)) :=
      funext fun i => funext fun j => coarsePlace_dist s.grid.lawful i j
    apply hmake
    · rw [he]
      exact scalar_kernel_bound (form_dist_mono hS hrS hMS')
    · rw [he]
      exact scalar_kernel_bound (form_dist_mono hS' hrS hMS')
    · rw [he]
      have hh : FormDistLe (scalarRoot (d.a₂ lam false s) -
          scalarRoot (d.a₂ lam false s')) 0 r (M*t) := by
        intro S
        simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero] using
          form_dist_mono hSd hrb (mul_le_mul_of_nonneg_right hMK ht) S
      change KernelLe _ _ (convKer (scalarRoot (d.a₂ lam false s) -
        scalarRoot (d.a₂ lam false s'))) _ _
      exact scalar_kernel_bound hh
  have hF : KernelPair y (fun e : EdgeOf Lattice => y e.1) r t
      (plaquetteFactor (lam := lam) d false s) (plaquetteFactor (lam := lam) d false s')
      (M*(M*M)) (M*(M*M)) (M*(M*M)+M*(M*M+M*M)) (M*(M*M)+M*(M*M+M*M)) := by
    unfold plaquetteFactor
    exact hscalar.mul (hC'.mul hJ)
  exact hF

theorem map_pair_budget {A : ℕ → ℝ} {F : FormClass} {p : PreliminaryFamily F}
    {a B lam : ℝ} (d : DefectFamily A p a B) {q : CorrectedFamily p lam}
    (R : RootFamily q) (hl : 0 ≤ lam) {r₀ M₀ bS MS b K L : ℝ}
    (hr₀ : 0 < r₀) (hM₀ : 0 < M₀) (hrp : r₀ ≤ p.c) (hrR : r₀ ≤ R.c)
    (hra : r₀ ≤ a) (hrS : r₀ ≤ bS)
    (hb : 0 < b) (hK : 0 < K) (hL : 0 ≤ L) (hMS : 0 < MS)
    (ell : ℕ) (hell : 0 < ell) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧
      ∀ (s s' : StepInput A p a B) (t : ℝ), s.g = s'.g → s.g.side = ell → 0 ≤ t →
        MapBudgetData d R false s r₀ M₀ → MapBudgetData d R false s' r₀ M₀ →
        FormDistLe s.κ s'.κ F.rate t → FormDistLe s.κ' s'.κ' F.rate t →
        KernelLe (fun e f : EdgeOf Lattice => s.g.centreDist e.1 f.1 / s.g.side)
          a (s.T-s'.T) (L*t) (L*t) →
        FormDistLe (scalarRoot (d.a₂ lam false s)) 0 bS MS →
        FormDistLe (scalarRoot (d.a₂ lam false s')) 0 bS MS →
        FormDistLe (scalarRoot (d.a₂ lam false s)) (scalarRoot (d.a₂ lam false s')) b (K*t) →
        MapPairBudget d R s s' r t M := by
  let r := min r₀ b
  have hr : 0 < r := lt_min hr₀ hb
  have hr₀' : r ≤ r₀ := min_le_left _ _
  have hrb : r ≤ b := min_le_right _ _
  let C := (1+lam*(128*Real.exp (2*p.c)*p.B))*(2*p.B^3)
  have hpB := p.B_pos
  have hRB := R.B_pos
  have hC : 0 < C := by dsimp [C]; positivity
  let M := 1 + M₀*ell + L + 2*R.B + C + 4*Real.exp r + MS + K + p.B + 2*p.B^3
  have hM : 0 < M := by dsimp [M]; positivity
  have h₁ : 0 ≤ M₀*ell := by positivity
  have h₂ : 0 ≤ 2*p.B^3 := by positivity
  have h₃ := (Real.exp_pos r).le
  have he : (1:ℝ) ≤ ell := by exact_mod_cast hell
  have hMM : M₀*ell ≤ M := by dsimp [M]; linarith
  have hM0' : M₀ ≤ M₀*ell := by simpa using mul_le_mul_of_nonneg_left he hM₀.le
  have hM0 : M₀ ≤ M := hM0'.trans hMM
  have hML : L ≤ M := by dsimp [M]; linarith
  have hMR : 2*R.B ≤ M := by dsimp [M]; linarith
  have hMC : C ≤ M := by dsimp [M]; linarith
  have hME : 4*Real.exp r ≤ M := by dsimp [M]; linarith
  have hMS' : MS ≤ M := by dsimp [M]; linarith
  have hMK : K ≤ M := by dsimp [M]; linarith
  have hMp : p.B ≤ M := by dsimp [M]; linarith
  have hMJ : 2*p.B^3 ≤ M := by dsimp [M]; linarith
  let N := M + 3*M^3
  have hN : 0 < N := by dsimp [N]; positivity
  have hMN : M ≤ N := le_add_of_nonneg_right (by positivity)
  have hM3 : M^3 ≤ N := by dsimp [N]; linarith [show 0 ≤ M^3 by positivity]
  have hM3' : 3*M^3 ≤ N := le_add_of_nonneg_left hM.le
  refine ⟨r, N, hr, hN, ?_⟩
  intro s s' t hg he' ht hs hs' hκ hκ' hT hS hS' hSd
  let x := finePlace s.g
  let y := coarsePlace s.g
  have hside : (1:ℝ) ≤ s.g.side := by rw [he']; exact he
  have hside' : 0 ≤ (s.g.side:ℝ) := by positivity
  have hxx (e f : EdgeOf Lattice) :
      r * ‖x e.1 - x f.1‖ ≤ r * euclNorm (e.1-f.1) := by
    change r * ‖finePlace s.g e.1 - finePlace s.g f.1‖ ≤ _
    rw [finePlace_dist s.grid.lawful]
    exact mul_le_mul_of_nonneg_left (div_le_self (Real.sqrt_nonneg _) hside) hr.le
  have hyy : (fun (e f : EdgeOf Lattice) => ‖y e.1-y f.1‖) =
      (fun e f => euclNorm (e.1-f.1)) :=
    funext fun e => funext fun f => coarsePlace_dist s.grid.lawful e.1 f.1
  have hwide {X Y : Type} {x : X → ℂ} {y : Y → ℂ} {J : X → Y → ℝ} :
      KernelLe (fun i j => ‖x i-y j‖) r₀ J M₀ M₀ →
      KernelLe (fun i j => ‖x i-y j‖) r J M M :=
    fun h => ObsEnergy.kernel_mono (cost_weaken h fun _ _ =>
      mul_le_mul_of_nonneg_right hr₀' (norm_nonneg _)) hM0 hM0
  have hmake {X Y : Type} {x : X → ℂ} {y : Y → ℂ} {J J' : X → Y → ℝ}
      (h : KernelLe (fun i j => ‖x i-y j‖) r J M M)
      (h' : KernelLe (fun i j => ‖x i-y j‖) r J' M M)
      (hd : KernelLe (fun i j => ‖x i-y j‖) r (J-J') (M*t) (M*t)) :
      KernelPair x y r t J J' M M M M :=
    ⟨hr.le, ht, hM.le, hM.le, hM.le, hM.le, h, h', hd⟩
  have hcoef {β β' : EdgeCoef} {k a' : ℝ} (h : β.DistLe β' a' (k*t))
      (hr' : r ≤ a') (hk : k ≤ M) :
      KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)) r
        (edgeKer β-edgeKer β') (M*t) (M*t) :=
    edgeKer_kernelLe (dist_mono h hr' (mul_le_mul_of_nonneg_right hk ht))
  have hroot {β β' : EdgeCoef} {z : Lattice → ℂ}
      (h : KernelLe (fun e f => ‖z e.1-z f.1‖) r (edgeKer β-edgeKer β')
        (R.B*t) (R.B*t)) :
      KernelLe (fun ρ f => ‖z (rowSite ρ)-z f.1‖) r
        (tall R.c₀ (edgeKer β)-tall R.c₀ (edgeKer β')) (M*t) (M*t) :=
    ObsEnergy.kernel_mono (tall_diff_budget z (mul_nonneg hRB.le ht) h)
      (mul_le_mul_of_nonneg_right (by linarith) ht)
      (by nlinarith only [mul_le_mul_of_nonneg_right hMR ht])
  have hRd := edgeKer_kernelLe (dist_mono (R.diff _ _ t s.form s'.form hκ)
    (hr₀'.trans hrR) le_rfl)
  have hRd' := edgeKer_kernelLe (dist_mono (R.diff _ _ t s.form' s'.form' hκ')
    (hr₀'.trans hrR) le_rfl)
  have A_right := hs'.A
  rw [← hg] at A_right
  have hA : KernelPair (fun ρ => x (rowSite ρ)) (fun e => x e.1) r t
      (fineTall R false s) (fineTall R false s') M M M M :=
    hmake (hwide hs.A) (hwide A_right) (hroot (cost_weaken hRd hxx))
  have Ac_right := hs'.A'
  rw [← hg] at Ac_right
  have hA' : KernelPair (fun ρ => y (rowSite ρ)) (fun e => y e.1) r t
      (coarseTall R s) (coarseTall R s') M M M M := by
    apply hmake (hwide hs.A') (hwide Ac_right)
    apply hroot
    rw [hyy]
    exact hRd'
  have hId := correctedInv_difference p.c_pos.le hl
    (p.inverse _ s.form).1 (p.inverse _ s'.form).1 (p.J_diff s.form s'.form hκ)
  have hId' := correctedInv_difference p.c_pos.le hl
    (p.inverse _ s.form').1 (p.inverse _ s'.form').1 (p.J_diff s.form' s'.form' hκ')
  have I_right := hs'.I
  rw [← hg] at I_right
  have hI : KernelPair (fun e => x e.1) (fun e => x e.1) r t
      (fineInv (lam := lam) false s) (fineInv (lam := lam) false s') M M M M := by
    apply hmake (hwide hs.I) (hwide I_right)
    apply cost_weaken (hcoef (k := C) _ (hr₀'.trans hrp) hMC) hxx
    simpa only [C, mul_assoc, Bool.false_eq_true, ite_false] using hId
  have Ic_right := hs'.I'
  rw [← hg] at Ic_right
  have hI' : KernelPair (fun e => y e.1) (fun e => y e.1) r t
      (coarseInv (lam := lam) s) (coarseInv (lam := lam) s') M M M M := by
    apply hmake (hwide hs.I') (hwide Ic_right)
    change KernelLe (fun e f => ‖y e.1-y f.1‖) r
      (edgeKer (correctedInv lam s.J')-edgeKer (correctedInv lam s'.J')) (M*t) (M*t)
    rw [hyy]
    apply hcoef (k := C) _ (hr₀'.trans hrp) hMC
    simpa only [C, mul_assoc, Bool.false_eq_true, ite_false] using hId'
  have hTb (u : StepInput A p a B) (hu : u.g = s.g) (h : MapBudgetData d R false u r₀ M₀) :
      KernelLe (fun e f => ‖x e.1-y f.1‖) r u.T M M := by
    have hh := h.T
    rw [hu, he'] at hh
    exact ObsEnergy.kernel_mono (cost_weaken hh fun _ _ =>
      mul_le_mul_of_nonneg_right hr₀' (norm_nonneg _))
      ((div_le_self hM₀.le he).trans hM0) hMM
  have hT' : KernelPair (fun e => x e.1) (fun e => y e.1) r t
      s.T s'.T M M M M := by
    apply hmake (hTb s rfl hs) (hTb s' hg.symm hs')
    have hd : (fun e f : EdgeOf Lattice => ‖x e.1-y f.1‖) =
        (fun e f => s.g.centreDist e.1 f.1 / s.g.side) :=
      funext fun e => funext fun f => mixedPlace_dist s.grid.lawful e.1 f.1
    rw [hd]
    exact ObsEnergy.kernel_mono (cost_weaken hT fun _ _ =>
      mul_le_mul_of_nonneg_right (hr₀'.trans hra)
        (div_nonneg (Real.sqrt_nonneg _) hside'))
      (mul_le_mul_of_nonneg_right hML ht) (mul_le_mul_of_nonneg_right hML ht)
  have hD := (KernelPair.const hr.le ht hM.le hM.le (hwide hs.D)).weaken
    hr.le le_rfl le_rfl le_rfl hM.le hM.le
  have hF := plaquette_pair (lam := lam) d hr hM ht (hr₀'.trans hrp) (hr₀'.trans hrS)
    hrb hMp hMJ hME hMS' hMK s s' hκ' hS hS' hSd
  have hw {X Y : Type} {x : X → ℂ} {y : Y → ℂ} {J J' : X → Y → ℝ}
      (h : KernelPair x y r t J J' M M M M) :
      KernelPair x y r t J J' N N N N :=
    h.weaken hr.le le_rfl hMN hMN hMN hMN
  refine ⟨hw hA, hw hA', hw hI, hw hI', hw hT', hw hD, ?_⟩
  have h₄ : M*(M*M) ≤ N := by
    calc
      _ = M^3 := by ring
      _ ≤ N := hM3
  have h₅ : M*(M*M)+M*(M*M+M*M) ≤ N := by
    calc
      _ = 3*M^3 := by ring
      _ ≤ N := hM3'
  exact hF.weaken hr.le le_rfl h₄ h₄ h₅ h₅

end SigmaModel.ObsIsometry
