module

public import SigmaModel.Proofs.Stiff.NinthDerivative.Pointwise
import SigmaModel.Statements.Stiff.RegularAssembly
import SigmaModel.Proofs.Stiff.Convexity.Proof
import SigmaModel.Proofs.Stiff.RegularOutput.Geometry
import SigmaModel.Proofs.Compact.LocalCentres.Decay
import SigmaModel.Proofs.Compact.Margins.Grid

/-!
# RegularNinthDerivative (P2:L2697–2706)

The ninth derivative of the output energy of the regular integral in the coarse field is at most
a constant times `b ^ 200`, uniformly in the volume. The energy is `-log F / b` with `F` the
regular factor. A derivative of `F` of order `k ≤ 9` is the integral of a derivative of the
integrand, which is bounded by `b ^ k` times the integrand times one plus a weighted sum of the
twentieth powers of the wall factors. The moment hypothesis of the statement, moved to the
regular integrand in `wall_moment`, gives `|∂ᵏ F| ≤ C b ^ (k + 20) F`.
-/

public section

open MeasureTheory Filter Set
open SigmaModel.Compact SigmaModel.CompactMinimumTools SigmaModel.Stiff SigmaModel.Pred
open SigmaModel.Hist SigmaModel.HistoryRegularIntegral
open scoped Topology ENNReal

namespace SigmaModel.RegularNinthDerivative

noncomputable section

variable {g : Grid} {d : ℕ}

/-- The sum over fine sites of a function of the block. -/
theorem sum_index_le (hg : g.Legal) (f : g.Y → ℝ) (hf : ∀ Y, 0 ≤ f Y) :
    ∑ x : g.X, f (g.index x) ≤ ((g.L : ℝ) + 1) ^ 2 * ∑ Y, f Y := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ g.index (fun x => f (g.index x)), Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  have h1 : ∑ x ∈ Finset.univ.filter (fun x => g.index x = Y), f (g.index x) =
      (g.block Y).card * f Y := by
    rw [Finset.sum_congr rfl (g := fun _ => f Y)
      (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (hf Y)
  exact_mod_cast CompactMargins.block_card g hg Y

/-- The sum of the decay factors of at most nine blocks. -/
theorem sum_decay_le (hg : g.Legal) {ac S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ R : ℕ, ∀ [NeZero R], ∀ o : Site R R, ∑ y, Real.exp (-ac * siteDist o y) ≤ S)
    {k : ℕ} (hk : k ≤ 9) (I : Fin k → g.Y) :
    ∑ x, ∑ j, decay g ac x (I j) ≤ 9 * (((g.L : ℝ) + 1) ^ 2 * S) := by
  have h1 (Y : g.Y) : ∑ x, decay g ac x Y ≤ ((g.L : ℝ) + 1) ^ 2 * S := by
    refine (sum_index_le hg (fun Z => Real.exp (-ac * siteDist Z Y))
      (fun _ => Real.exp_nonneg _)).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine le_of_eq_of_le (Finset.sum_congr rfl fun Z _ => ?_) (hS g.coarse Y)
    rw [show siteDist Z Y = siteDist Y Z from Bg.PathGeometry.dist_comm Z Y]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun j _ => h1 (I j)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
    (mul_nonneg (by positivity) hS0)

/-- The constants of the integrand do not depend on how the tests are named. -/
theorem sizes_transport {t t' : Tests} {χ : PassProfile (2*t.σ^2) (4*t.σ^2)}
    {χ' : PassProfile (2*t'.σ^2) (4*t'.σ^2)} (h : t = t') (hχ : HEq χ χ')
    (z : Sizes d t' χ') (Ks Ch R : ℝ) : ∃ z₂ : Sizes d t χ, jetC z₂ Ks Ch R = jetC z Ks Ch R := by
  subst h
  cases hχ
  exact ⟨z, rfl⟩

/-- The derivatives of a logarithm from bounds relative to the function. -/
theorem log_jet_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {x : E}
    (hF : ContDiffAt ℝ 9 F x) (hF0 : 0 < F x) (dir : Fin 9 → E) {Q b : ℝ} (hQ : 1 ≤ Q)
    (hb : 1 ≤ b)
    (hpart : ∀ (c : OrderedFinpartition 9) (m : Fin c.length),
      |iteratedFDeriv ℝ (c.partSize m) F x (dir ∘ c.emb m)| ≤
        Q * b ^ (c.partSize m + 20) * F x) :
    |iteratedFDeriv ℝ 9 (fun y => Real.log (F y)) x dir| ≤
      partCount * (Nat.factorial 9 : ℝ) * Q ^ 9 * b ^ 189 := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  have h0 : 0 ≤ (Nat.factorial 9 : ℝ) * Q ^ 9 * b ^ 189 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hQ0 _)) (pow_nonneg hb0 _)
  have hterm (c : OrderedFinpartition 9) :
      |iteratedDeriv c.length Real.log (F x) *
        ∏ m, iteratedFDeriv ℝ (c.partSize m) F x (dir ∘ c.emb m)| ≤
        (Nat.factorial 9 : ℝ) * Q ^ 9 * b ^ 189 := by
    have hsizes : ∑ m, c.partSize m = 9 := by
      have hbij : Function.Bijective
          (fun p : Σ m, Fin (c.partSize m) => c.emb p.1 p.2) :=
        ⟨c.emb_injective, fun j => ⟨⟨c.index j, c.invEmbedding j⟩, c.emb_invEmbedding j⟩⟩
      have h1 := Fintype.card_of_bijective hbij
      simpa only [Fintype.card_sigma, Fintype.card_fin] using h1
    have hlen := c.length_le
    obtain ⟨n, hn⟩ : ∃ n, c.length = n + 1 := by
      refine ⟨c.length - 1, ?_⟩
      have h1 := (c.index ⟨0, by norm_num⟩).isLt
      omega
    have hlog : |iteratedDeriv c.length Real.log (F x)| ≤
        (Nat.factorial 9 : ℝ) * (F x)⁻¹ ^ c.length := by
      rw [hn, iteratedDeriv_succ', Real.deriv_log', iteratedDeriv_eq_iterate, iter_deriv_inv,
        abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
        show (-1 - (n : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        ← inv_pow, abs_of_nonneg (pow_nonneg (inv_nonneg.2 hF0.le) _)]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (inv_nonneg.2 hF0.le) _)
      exact_mod_cast Nat.factorial_le (show n ≤ 9 by omega)
    have hprod : |∏ m, iteratedFDeriv ℝ (c.partSize m) F x (dir ∘ c.emb m)| ≤
        Q ^ c.length * b ^ (9 + 20 * c.length) * F x ^ c.length := by
      rw [Finset.abs_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun m _ => hpart c m).trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
        Finset.sum_add_distrib, hsizes, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm c.length]
    rw [abs_mul]
    refine (mul_le_mul hlog hprod (abs_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.2 hF0.le) _))).trans ?_
    have h1 : (F x)⁻¹ ^ c.length * F x ^ c.length = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hF0.ne', one_pow]
    have h2 : Q ^ c.length * b ^ (9 + 20 * c.length) ≤ Q ^ 9 * b ^ 189 :=
      mul_le_mul (pow_le_pow_right₀ hQ hlen) (pow_le_pow_right₀ hb (by omega))
        (pow_nonneg hb0 _) (pow_nonneg hQ0 _)
    calc _ = (Nat.factorial 9 : ℝ) * (Q ^ c.length * b ^ (9 + 20 * c.length)) *
          ((F x)⁻¹ ^ c.length * F x ^ c.length) := by ring
      _ ≤ _ := by
        rw [h1, mul_one, mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  rw [iteratedFDeriv_scalar_comp (Ψ := Real.log) (u := F) (x := x)
    ((Real.contDiffAt_log.2 hF0.ne').of_le le_top) hF]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun c _ => hterm c).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (card_le_partCount le_rfl) h0).trans_eq (by ring)

/-- The derivatives of the regular factor relative to the factor. -/
theorem factor_jet {D : ConditionalData g d} (h : Regular D) {ac Ks Ch : ℝ}
    (hc : Controls D ac Ks Ch) (z : Sizes d D.tests D.penCut) {V : Config g.Y (d+1)}
    (hV : V ∈ chart (2 * D.tests.τ)) {A R : ℝ} (hA : 0 ≤ A)
    (hw : ∀ x, Integrable (fun q => wallFactor D V x q ^ 20 * cutIntegrand D V q)
        (productUnif g.X (d+1)) ∧
      ∫ q, wallFactor D V x q ^ 20 * cutIntegrand D V q ∂productUnif g.X (d+1) ≤
        (A * (1 + D.b)) ^ 20 * ∫ q, cutIntegrand D V q ∂productUnif g.X (d+1))
    {k : ℕ} (hk : k ≤ 9) (I : Fin k → g.Y) (v : Fin k → Amb (d+1)) (hv : ∀ j, ‖v j‖ ≤ 1)
    (hR : ∑ x, ∑ j, decay g ac x (I j) ≤ R) :
    |iteratedFDeriv ℝ k h.factor (fun Y => (V Y : Amb (d+1))) (dirs I v)| ≤
      jetC z Ks Ch R * (1 + R * (2 * A) ^ 20) * D.b ^ (k + 20) *
        h.factor (fun Y => (V Y : Amb (d+1))) := by
  set w₀ : g.Y → Amb (d+1) := fun Y => (V Y : Amb (d+1)) with hw₀
  have hmem : w₀ ∈ ambientChart (chart (R := g.coarse) (n := d+1) (2 * D.tests.τ)) :=
    chart_ambient_coe _ hV
  have : IsProbabilityMeasure (sphUnif (d+1)) := isProbabilityMeasure_sphUnif (Nat.succ_pos d)
  have : IsProbabilityMeasure (productUnif g.X (d+1)) := by
    unfold productUnif
    infer_instance
  have hb := hc.b_one
  have hb0 : 0 ≤ D.b := zero_le_one.trans hb
  set F : ℝ := ∫ q, cutIntegrand D V q ∂productUnif g.X (d+1) with hF
  have hfac : h.factor w₀ = F := (h.factor_eq hV).1
  have hF0 : 0 < F := (h.factor_eq hV).2
  set ρ : g.X → ℝ := fun x => ∑ j, decay g ac x (I j) with hρdef
  have hρ0 (x : g.X) : 0 ≤ ρ x := Finset.sum_nonneg fun _ _ => (decay_pos _ _ _).le
  have hR0 : 0 ≤ R := (Finset.sum_nonneg fun x _ => hρ0 x).trans hR
  set J := jetC z Ks Ch R with hJ
  have hJ0 : 0 ≤ J := jetC_nonneg z hc.Ks_nonneg hc.Ch_nonneg hR0
  have hcut : Integrable (cutIntegrand D V) (productUnif g.X (d+1)) :=
    (h.continuous_cutIntegrand hV).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  set bnd : Config g.X (d+1) → ℝ := fun q => J * D.b ^ k * (cutIntegrand D V q +
    ∑ x, ρ x * (wallFactor D V x q ^ 20 * cutIntegrand D V q)) with hbnd
  have hsumi : Integrable (fun q => ∑ x, ρ x * (wallFactor D V x q ^ 20 * cutIntegrand D V q))
      (productUnif g.X (d+1)) :=
    integrable_finsetSum _ fun x _ => (hw x).1.const_mul _
  have hbndi : Integrable bnd (productUnif g.X (d+1)) := (hcut.add hsumi).const_mul _
  have hpoint (q : Config g.X (d+1)) : ‖iteratedFDeriv ℝ k
      (fun u => h.kernel (u, fun x => (q x : Amb (d+1)))) w₀ (dirs I v)‖ ≤ bnd q := by
    rw [Real.norm_eq_abs]
    refine (kernel_jet h hc z hV q hk I v hv hR).trans_eq ?_
    have hsum : ∑ x, ρ x * (wallFactor D V x q ^ 20 * cutIntegrand D V q) =
        cutIntegrand D V q * ∑ x, ρ x * wallFactor D V x q ^ 20 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp only [hbnd]
    rw [hsum, ← hJ]
    ring
  have hint : ∫ q, bnd q ∂productUnif g.X (d+1) ≤
      J * D.b ^ k * (F + R * ((A * (1 + D.b)) ^ 20 * F)) := by
    have h1 : ∫ q, bnd q ∂productUnif g.X (d+1) = J * D.b ^ k *
        (F + ∑ x, ρ x * ∫ q, wallFactor D V x q ^ 20 * cutIntegrand D V q
          ∂productUnif g.X (d+1)) := by
      simp only [hbnd]
      rw [integral_const_mul, integral_add hcut hsumi,
        integral_finsetSum _ fun x _ => (hw x).1.const_mul _]
      simp only [integral_const_mul, ← hF]
    rw [h1]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
      (mul_nonneg hJ0 (pow_nonneg hb0 _))
    refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hw x).2 (hρ0 x)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hR
      (mul_nonneg (pow_nonneg (mul_nonneg hA (by linarith)) _) hF0.le)
  have hder : iteratedFDeriv ℝ k h.factor w₀ (dirs I v) =
      ∫ q, iteratedFDeriv ℝ k (fun u => h.kernel (u, fun x => (q x : Amb (d+1)))) w₀
        (dirs I v) ∂productUnif g.X (d+1) := by
    rw [h.factor_smooth.2 k w₀ hmem,
      ContinuousMultilinearMap.integral_apply (h.integrable_deriv k hmem)]
  rw [hder, ← Real.norm_eq_abs, hfac]
  refine (norm_integral_le_of_norm_le hbndi (Eventually.of_forall hpoint)).trans
    (hint.trans ?_)
  have h1 : (A * (1 + D.b)) ^ 20 ≤ (2 * A) ^ 20 * D.b ^ 20 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg hA (by linarith)) ?_ _
    nlinarith only [hA, hb]
  have h2 : 1 ≤ D.b ^ 20 := one_le_pow₀ hb
  have h3 : F + R * ((A * (1 + D.b)) ^ 20 * F) ≤ (1 + R * (2 * A) ^ 20) * D.b ^ 20 * F := by
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hF0.le) hR0
    have h5 := le_mul_of_one_le_left hF0.le h2
    nlinarith only [h4, h5]
  refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg hJ0 (pow_nonneg hb0 _))).trans_eq ?_
  rw [pow_add]
  ring

end

end SigmaModel.RegularNinthDerivative

namespace SigmaModel

open SigmaModel.RegularNinthDerivative

theorem RegularNinthDerivative.proof : RegularNinthDerivative.Stmt := by
  intro d hd
  refine ⟨200, by norm_num, ?_⟩
  intro φ hφ c B a vh hc hB ha hvh trunc radial csp hcsp
  obtain ⟨cstar, Cstar, hcs, -, hconv⟩ :=
    ConditionalConvexity.proof d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨L₁, hL₁, hconv⟩ := hconv csp hcsp
  obtain ⟨L₂, hL₂, hgeo⟩ := RegularOutput.support_bounds hB ha
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _),
    fun L hL h8 M hM M' p Cc ac hM' hp hCc hac => ?_⟩
  set M0 : ℝ := ∑ i ∈ Finset.range 9, M i with hM0def
  have hM0 : 0 < M0 := Finset.sum_pos (fun i _ => hM i) ⟨0, Finset.mem_range.2 (by norm_num)⟩
  obtain ⟨τ₁, σ₁, CL, cL, hτ₁, hτ₁1, hσ₁, hσ₁1, -, -, hconv⟩ :=
    hconv L ((le_max_left _ _).trans hL) h8 M0 M' p Cc ac hM0 hM' hp hCc hac
  obtain ⟨τ₂, σ₂, hτ₂, -, hσ₂, -, hgeo⟩ := hgeo L ((le_max_right _ _).trans hL) hCc hac
  refine ⟨min τ₁ τ₂, min σ₁ σ₂, lt_min hτ₁ hτ₂, (min_le_left _ _).trans_lt hτ₁1,
    lt_min hσ₁ hσ₂, (min_le_left _ _).trans_lt hσ₁1,
    fun tests htests hrad penCut wallCut j Ader Ch ch hCh hch A hA => ?_⟩
  obtain ⟨b₁, hb₁, N₀, -, hconv⟩ := hconv tests htests
    (hrad.mono (min_le_left _ _) (min_le_left _ _)) penCut wallCut j Ader Ch ch hCh hch
  obtain ⟨sz⟩ := exists_sizes d htests penCut
  obtain ⟨S, hS1, hS⟩ := CompactLocalCentres.exp_siteDist_sum hac
  set Ks : ℝ := ∑ m ∈ Finset.range 10, |Ader m| with hKsdef
  set R : ℝ := 9 * (((L : ℝ) + 1) ^ 2 * S) with hRdef
  set Q : ℝ := max 1 (jetC sz Ks Ch R * (1 + R * (2 * A) ^ 20)) with hQdef
  refine ⟨max b₁ 1, partCount * (Nat.factorial 9 : ℝ) * Q ^ 9 + 1, le_max_right _ _, ?_, ?_⟩
  · have := partCount_nonneg
    have : 0 ≤ Q := zero_le_one.trans (le_max_left _ _)
    positivity
  intro g hgL D θ hDφ hDt hDtr hDr hDp hDw hb hin hθ1 _ _ hmom V hV' I v hv
  have hV : V ∈ chart (2 * D.tests.τ) := by rw [hDt]; exact hV'
  have hb1 : 1 ≤ D.b := (le_max_right _ _).trans hb
  have hin' := hin
  obtain ⟨hg, hbump, hvalid, hprec, hquad, hstep, hbτ, ⟨Sstar, hcentres⟩, hhist⟩ := hin
  have hradD : ConditionalRadii D.tests (min τ₁ τ₂) (min σ₁ σ₂) := hDt.symm ▸ hrad
  have hτ : 0 < D.tests.τ := hradD.1
  have hτ1 : D.tests.τ < 1 := hvalid.2.2.2.2.2.1
  have hV4 : V ∈ chart (4 * D.tests.τ) := fun e => (hV e).trans_le (by linarith)
  have hgeo := hgeo hgL hg hbump hprec hcentres
    (hradD.mono (min_le_right _ _) (min_le_right _ _))
  -- the convexity of the potentials with a finite wall index
  have hstep' : StepRegular D.tests.τ csp D.b (fun _ => M0) M' p D.incoming.U D.incoming.K := by
    refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, fun m hm1 hm8 J u hu q hq => ?_⟩
    have h1 := hstep.2.2.2 m hm1 hm8 J u hu q hq
    refine ⟨h1.1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)), h1.2⟩
    exact Finset.single_le_sum (f := M) (fun i _ => (hM i).le)
      (Finset.mem_range.2 (by omega))
  have hinput : D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => M0) Ader j :=
    ⟨hg, hbump, hvalid, hprec, hquad, hstep', hbτ, ⟨Sstar, hcentres⟩, hhist⟩
  obtain ⟨-, ⟨E, hE⟩, hlaw⟩ := hconv g hgL D hDφ hDt hDtr hDr hDw hDp
    ((le_max_left _ _).trans hb) hinput V hV'
  obtain ⟨_, _, _, _, hN⟩ := hlaw E hE
  have hint (N : ℕ) (hNN : N₀ ≤ N) :
      Integrable (fun z => Real.exp (-D.b * D.WM V E N z)) :=
    (hN (some N) fun m hm => by cases hm; exact hNN).2.2.1
  -- the regular integrand
  have hsmoothS : ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun V x => (D.centres V x : Amb (d+1))))
      (ambientChart (chart (2 * D.tests.τ))) := by
    refine contDiffOn_pi.mpr fun x => ?_
    have hsub : ambientChart (chart (R := g.coarse) (n := d+1) (2 * D.tests.τ)) ⊆
        ambientChart (chart (4 * D.tests.τ)) :=
      fun _ hu => ⟨hu.choose, fun e => (hu.choose_spec e).trans_le (by linarith)⟩
    refine ((hcentres.2.1.2.2 x).mono hsub).congr fun u hu => ?_
    rw [normalizedExtension_apply _ _ hu.choose, normalizedExtension_apply _ _ hu.choose]
  have hsub : chart D.tests.τ ×ˢ (chart (2 * D.tests.τ) : Set (Config g.Y (d+1))) ⊆
      D.HistoryDomain :=
    fun _ hr => ⟨hr.1, fun e => (hr.2 e).trans_le (by linarith)⟩
  have hreg : Regular D :=
    { valid := hvalid
      smoothU := hstep.1
      smoothS := hsmoothS
      residual := fun W hW => (hgeo W hW).2
      smoothZ := hhist.2.1.mono fun _ hu => ⟨hu.choose, hsub hu.choose_spec⟩
      positive := fun r hr => hhist.2.2.1 r (hsub hr) }
  have hbase : Base D V E :=
    { valid := hvalid
      frame := hE
      sigma_small := by
        have h1 : D.tests.σ ≤ min σ₁ σ₂ * D.tests.τ := hradD.2.2.2.1
        have h2 : min σ₁ σ₂ < 1/100 := (min_le_left _ _).trans_lt hσ₁1
        have h3 : min σ₁ σ₂ * D.tests.τ ≤ min σ₁ σ₂ :=
          mul_le_of_le_one_right (le_min hσ₁.le hσ₂.le) hτ1.le
        linarith
      b_pos := zero_lt_one.trans_le hb1
      close := (hgeo V hV).1
      support := fun q hq e =>
        (((hgeo V hV).2 q hq).1 e).trans (half_lt_self hτ)
      positive := fun q hq => hhist.2.2.1 (q, V) ⟨hq, hV4⟩ }
  have hcontrols : Controls D ac Ks Ch :=
    { b_one := hb1
      ac_nonneg := hac.le
      Ks_nonneg := Finset.sum_nonneg fun _ _ => abs_nonneg _
      Ch_nonneg := hCh.le
      centres := by
        intro W hW x m hm1 hm9 J u hu i
        have hW4 : W ∈ chart (4 * D.tests.τ) := fun e => (hW e).trans_le (by linarith)
        have h1 := hcentres.2.2.2.1 m W hW4 x m hm1 le_rfl J u hu
        refine h1.trans (mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        · refine (le_abs_self _).trans ?_
          exact Finset.single_le_sum (f := fun m => |Ader m|) (fun _ _ => abs_nonneg _)
            (Finset.mem_range.2 (by omega))
        · have h2 := CompactLocalCentres.siteDist_le_diameter (Fin.cons (g.index x) J) 0 i.succ
          rw [Fin.cons_zero, Fin.cons_succ] at h2
          exact mul_le_mul_of_nonpos_left (by exact_mod_cast h2) (by linarith)
      history := by
        intro q hq W hW m hm1 hm9 J u hu
        have hW4 : W ∈ chart (4 * D.tests.τ) := fun e => (hW e).trans_le (by linarith)
        have hadm : Hist.admissibleJet (X := g.X) (Sum.inr ∘ J) := by
          refine ⟨hm1, ?_⟩
          rcases Nat.lt_or_ge m 9 with h | h
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by omega, fun _ => rfl⟩
        have h1 := (hhist.2.2.2.2 (q, W) ⟨hq, hW4⟩ m (Sum.inr ∘ J) u hadm hu).1
        refine h1.trans (mul_le_of_le_one_right hCh.le (Real.exp_le_one_iff.2 ?_))
        have h2 : 0 ≤ ch * D.b := mul_nonneg hch.le (zero_le_one.trans hb1)
        have h3 : 0 ≤ vh * diameter (blockLabel g ∘ Sum.inr ∘ J) :=
          mul_nonneg hvh.le (Nat.cast_nonneg _)
        linarith }
  -- the wall moments under the regular integrand
  have hAb : 0 ≤ A * (1 + D.b) := mul_nonneg hA.le (by linarith)
  have hwm (x : g.X) := wall_moment hbase (hreg.continuous_cutIntegrand hV) N₀ hint hAb x
    fun N => hmom V hV' E hE N x
  obtain ⟨z, hz⟩ := sizes_transport (d := d) hDt hDp sz Ks Ch R
  -- the derivatives of the regular factor
  set w₀ : g.Y → Amb (d+1) := fun Y => (V Y : Amb (d+1)) with hw₀
  have hmem : w₀ ∈ ambientChart (chart (R := g.coarse) (n := d+1) (2 * D.tests.τ)) :=
    chart_ambient_coe _ hV
  have hF0 : 0 < hreg.factor w₀ := by
    rw [(hreg.factor_eq hV).1]
    exact (hreg.factor_eq hV).2
  have hFs : ContDiffAt ℝ 9 hreg.factor w₀ :=
    (hreg.factor_smooth.1.contDiffAt ((isOpen_ambientChart (isOpen_chart (R := g.coarse)
      (n := d+1) (2 * D.tests.τ))).mem_nhds hmem)).of_le
        (WithTop.coe_le_coe.2 (le_top : (9 : ℕ∞) ≤ ⊤))
  have hQ1 : 1 ≤ Q := le_max_left _ _
  have hpart (c : OrderedFinpartition 9) (m : Fin c.length) :
      |iteratedFDeriv ℝ (c.partSize m) hreg.factor w₀ (dirs I v ∘ c.emb m)| ≤
        Q * D.b ^ (c.partSize m + 20) * hreg.factor w₀ := by
    have hs : c.partSize m ≤ 9 := c.partSize_le m
    have hR : ∑ x, ∑ i, decay g ac x ((I ∘ c.emb m) i) ≤ R := by
      refine (sum_decay_le hg (zero_le_one.trans hS1) hS hs (I ∘ c.emb m)).trans_eq ?_
      rw [hRdef, hgL]
    have h1 := factor_jet hreg hcontrols z hV hA.le hwm hs (I ∘ c.emb m) (v ∘ c.emb m)
      (fun _ => hv _) hR
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (pow_nonneg (zero_le_one.trans hb1) _)) hF0.le)
    rw [hz]
    exact le_max_right _ _
  have hlog := log_jet_bound hFs hF0 (dirs I v) hQ1 hb1 hpart
  -- the output energy
  have hθ0 : θ ≠ 0 := by linarith
  have hev : normalizedExtension (fun V' => θ * D.output θ V') =ᶠ[𝓝 w₀]
      fun w => (-D.b⁻¹) • Real.log (hreg.factor w) := by
    filter_upwards [hreg.factor_eventually hV,
      (isOpen_ambientChart (isOpen_chart (R := g.coarse) (n := d+1)
        (2 * D.tests.τ))).mem_nhds hmem] with w hw hwm
    obtain ⟨hw0, -⟩ := hwm
    rw [normalizedExtension_apply _ _ hw0] at hw
    rw [normalizedExtension_apply _ _ hw0, ← hw, smul_eq_mul]
    unfold ConditionalData.output Grid.nextEnergy
    have := hb1
    field_simp
  have hjet : jet (fun V' => θ * D.output θ V') V I v =
      (-D.b⁻¹) * iteratedFDeriv ℝ 9 (fun w => Real.log (hreg.factor w)) w₀ (dirs I v) := by
    unfold jet
    rw [(hev.iteratedFDeriv ℝ 9).self_of_nhds,
      iteratedFDeriv_const_smul_apply' (hFs.log hF0.ne'), smul_apply, smul_eq_mul]
    rfl
  rw [hjet, abs_mul, abs_neg, abs_inv, abs_of_pos (zero_lt_one.trans_le hb1)]
  refine (mul_le_mul (inv_le_one_of_one_le₀ hb1) hlog (abs_nonneg _) zero_le_one).trans ?_
  rw [one_mul]
  have h1 : 0 ≤ partCount * (Nat.factorial 9 : ℝ) * Q ^ 9 :=
    mul_nonneg (mul_nonneg partCount_nonneg (Nat.cast_nonneg _))
      (pow_nonneg (zero_le_one.trans hQ1) _)
  exact mul_le_mul (by linarith) (pow_le_pow_right₀ hb1 (by norm_num))
    (pow_nonneg (zero_le_one.trans hb1) _) (by linarith)

end SigmaModel
