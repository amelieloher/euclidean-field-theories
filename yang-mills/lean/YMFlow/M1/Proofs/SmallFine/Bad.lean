module

public import YMFlow.M1.Proofs.SmallFine.Det
public import YMFlow.M1.Defs.Common

/-!
# SmallFine, helper: Steps 2 and 3 of the note (note:1511-1513)

On `𝒰 ∩ 𝒢` the cube gauge `g̃ = g̃(U_m)` of Statement 5.11 for the cube `Ỹ` (corner `bo - b(R_Y + R₀ + 2)`,
side `d = 2b(R_Y + R₀ + 2) + 1`) and `δ = θ` gives `|(g'U)_f| ≤ (8b+1)·3dθ + (θ + Cdθ) + s(log α)^D` for
the links `f` of `bY` (`Bad.bad_det`, with `Det.det_bound`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.SmallFine

variable {N : ℕ} {ε : ℝ}

/-- The body of Statement 5.11 for the constant `C`, with `InCornerCube z d` written out. -/
def CGBody (K : Construction N ε) (C : ℝ) : Prop :=
  ∀ (Lc Lf : ℕ+) (h : (Lf : ℕ) = K.b * Lc) (z : Pt (Torus Lf)) (d : ℕ),
    1 ≤ d → 2 * d < (Lf : ℕ) →
    ∃ gt : Field (Torus Lf) (SU N) → Gauge (Torus Lf) N, Continuous gt ∧
      ∀ (δ : ℝ) (U : Field (Torus Lf) (SU N)), 0 ≤ δ →
        (∀ p : Plaq (Torus Lf), PlaqWithin (fun x => ∀ α, (x α - z α).val < d) p →
          absSU (hol U p) ≤ δ) →
        (∀ f ∈ linksWithin (fun x : Pt (Torus Lf) => ∀ α, (x α - z α).val < d),
          absSU (gaugeAct (gt U) U f) ≤ 3 * d * δ) ∧
        (C * d * δ ≤ 1 → ∀ e : Link (Torus Lc),
          (∀ x : Pt (Torus Lf), pdist x (coarsePt h e.1) ≤ (K.R₀ + 2) * K.b →
            ∀ α, (x α - z α).val < d) →
          (∀ ω ω' : Ω Lc, K.Q h U ω e = K.Q h U ω' e) ∧
          (∀ ω ω' : Ω Lc, K.Q h (gaugeAct (gt U) U) ω e = K.Q h (gaugeAct (gt U) U) ω' e) ∧
          ∀ ω : Ω Lc,
            K.Q h (gaugeAct (gt U) U) ω e =
                gt U (coarsePt h e.1) * K.Q h U ω e * (gt U (coarsePt h e.tgt))⁻¹ ∧
              absSU (K.Q h (gaugeAct (gt U) U) ω e) ≤ C * d * δ)

theorem inCorner_pdist {Lc Lf : ℕ+} {b : ℕ} (h : (Lf : ℕ) = b * Lc) {o y : Pt (Torus Lc)} {R R₀ : ℕ}
    (hy : InCubeT o R y) (hd : 2 * b * (R + R₀ + 2) + 1 ≤ (Lf : ℕ)) (x : Pt (Torus Lf))
    (hx : pdist x (coarsePt h y) ≤ (R₀ + 2) * b) : InCorner h o R R₀ x := by
  intro α
  refine inCorner_of h hy hd x (fun α => ⟨(x α - coarsePt h y α).valMinAbs, ?_, ?_⟩) α
  · have h1 : ((x α - coarsePt h y α).valMinAbs).natAbs ≤ pdist x (coarsePt h y) :=
      Finset.le_sup (f := fun i => CoordAbs.cabs (x i - coarsePt h y i)) (Finset.mem_univ α)
    have h2 : (((x α - coarsePt h y α).valMinAbs).natAbs : ℤ) ≤ (b : ℤ) * (R₀ + 2) := by
      have : ((x α - coarsePt h y α).valMinAbs).natAbs ≤ (R₀ + 2) * b := h1.trans hx
      rw [mul_comm]; exact_mod_cast this
    rwa [Int.abs_eq_natAbs]
  · rw [ZMod.coe_valMinAbs]; ring

variable {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

/-- **Steps 2 and 3**: the bound of `|(g'U)_f|` on the links of `bY`, on `𝒰 ∩ 𝒢`. -/
theorem bad_det (hSU : AbsAx N) (hN : 0 < N) (hexp : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (hL : LogRadius N c₁) (S : EventSetting F m hm1 c₁ χ₀ D) (CG θ : ℝ) (hCGpos : 0 ≤ CG) (hα1 : 1 ≤ F.βs m)
    (hCG : CGBody K CG)
    (d : ℕ) (hd : d = 2 * K.b * (S.RY + K.R₀ + 2) + 1) (hdL : 2 * d < (F.side m : ℕ))
    (hθ : 0 ≤ θ) (hCd : CG * d * θ ≤ 1)
    (U : Field (Torus (F.side m)) (SU N)) (ζ : Field (Torus (F.side (m + 1))) (SU N))
    (ω : Ω (F.side (m + 1)))
    (hU : ∀ p : Plaq (Torus (F.side m)), PlaqWithin (fun x => ∀ α, (x α - cornerPt (F.side_succ hm1) S.o S.RY K.R₀ α).val < d) p →
      absSU (hol U p) ≤ θ)
    (hζ : ∀ e, LinkOfCubeT S.o S.RY e → absSU (ζ e) ≤ θ)
    (hV : (fun e => ζ e * K.Q (F.side_succ hm1) U ω e) ∈ S.𝒰) :
    ∀ f, LinkOfCellsT (F.side_succ hm1) S.o S.RY f →
      absSU (gaugeAct (S.gPrime U (fun e => ζ e * K.Q (F.side_succ hm1) U ω e)) U f) ≤
        (8 * K.b + 1) * (3 * d * θ) + (θ + CG * d * θ) + (F.βs m) ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m) ^ D := by
  set h := F.side_succ hm1 with hh
  set V : Field (Torus (F.side (m + 1))) (SU N) := fun e => ζ e * K.Q h U ω e with hVdef
  have hd' : 2 * K.b * (S.RY + K.R₀ + 2) + 1 ≤ (F.side m : ℕ) := by omega
  have key : ∀ x, InCorner h S.o S.RY K.R₀ x → ∀ α, (x α - cornerPt h S.o S.RY K.R₀ α).val < d :=
    fun x hx => by rw [hd]; exact hx
  obtain ⟨gt, -, hgt⟩ := hCG _ _ h (cornerPt h S.o S.RY K.R₀) d (by omega) hdL
  obtain ⟨h1, h2⟩ := hgt θ U hθ hU
  have hB1 : 0 ≤ 3 * (d : ℝ) * θ := by positivity
  have hB2 : 0 ≤ θ + CG * d * θ := by positivity
  have hB3 : 0 ≤ (F.βs m) ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m) ^ D :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Real.log_nonneg hα1) _)
  refine det_bound hSU hN h S.o S.RY K.R₀ hd' (S.g V) (gt U) U V _ _ _ hB1 hB2 hB3
    (fun f hf1 hf2 => h1 f ⟨key _ hf1, key _ hf2⟩) (fun e he => ?_) (fun e he => ?_)
  · have hnb : ∀ x : Pt (Torus (F.side m)), pdist x (coarsePt h e.1) ≤ (K.R₀ + 2) * K.b →
        ∀ α, (x α - cornerPt h S.o S.RY K.R₀ α).val < d := fun x hx =>
      key x (inCorner_pdist h he.1 hd' x hx)
    obtain ⟨hq, hqb⟩ := (h2 hCd e hnb).2.2 ω
    have e1 : gt U (coarsePt h e.1) * V e * (gt U (coarsePt h e.tgt))⁻¹ =
        (gt U (coarsePt h e.1) * ζ e * (gt U (coarsePt h e.1))⁻¹) *
          K.Q h (gaugeAct (gt U) U) ω e := by
      rw [hq]; simp only [hVdef]; group
    rw [e1]
    refine (hSU.1 _ _).trans ?_
    rw [hSU.2.1]
    exact add_le_add (hζ e he) hqb
  · have hev := S.event V hV e he
    refine (hexp _ |>.trans' ?_).trans hev.2
    rw [(hL.2.2.1 _ hev.1).2.1]
end YMFlow.M1.SmallFine
