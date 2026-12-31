module

public import YMFlow.M456.Statements.Common

/-!
# M6, Sections 13.2 and 13.4 (s.cubeproblem, s.cuberestrict) and Theorem E

`YMFlow.M456.CubeProblem.Stmt` (x.cubeproblem, 13:115-143), `GaussianEnergy.Stmt` (x.gaussianenergy,
13:303-312), `QuadApprox.Stmt` (l.quadapprox, 13:314-321), `QuadTransfer.Stmt` (l.quadtransfer, 13:337-344),
`SeparatedTest.Stmt` (l.separatedtest, 13:378-385), `TheoremE.Stmt` (t.cubeenergy, 01:194-200, proof
13:436-460, in the θ-form; its root `RootM6.Stmt` is composed in `Roots.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal ContDiff

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

namespace M456

/-! ## x.cubeproblem -/

namespace CubeProblem

/-- **x.cubeproblem** (13:115-143), the least energies in a cube, at every level where `U_m` is defined, for
`F(V) = ρ(V(p))` (`plaqRho`), `μ = μ_m` and every integer `R ≥ 2` with `2R + 1 < L/ℓ_m`; `𝔡_R`, `𝖷_F`,
`𝖷_{F,R}` and the energy norm are `InFdOn`/`InFdCube`, `IsSolutionXF`, `IsSolutionXFR`, `hsNorm`.
Clause map:
* "The gradient~$\partial F$ lies in~$\fd_R$" (13:123) → `InFdOn μ S (gradField plaqRho)`;
* "By the proof of Lemma l.hs, it is represented by the solution $\mathsf X_F$. Let $\mathsf X_{F,R}$ be the
  orthogonal projection" (13:121) → both exist;
* "Hence $\cgm_{*,m}=\|\mathsf X_F\|_{\cH_m}^{-2}$, $\cgm^{\rm D}_{m,R}=\|\mathsf X_{F,R}\|_{\cH_m}^{-2}$"
  (13:125-127; "so $\mathsf X_{F,R}\ne0$") → for every solution and every projection, with positive norms;
* "Since $\fd_R$ is a subspace, $\cgm^{\rm D}_{m,R}\ge\cgm_{*,m}$" (13:131);
* (e.dualdifference) (13:132-134) → for all real `u, v`, with `Flow.Jdefect`;
* (e.projection) (13:139-141) for `f = α(F - E_mF)`, `𝖷_f = α𝖷_F`, `𝖷_{f,R} = α𝖷_{F,R}` → the ratio identity
  (the factor `α` cancels) and `‖𝖷_f - 𝖷_{f,R}‖² = min_{𝖷∈𝔡_R} E_m[|∂*𝖷 - f|² + |d𝖷|²]` (`cubeResidual`).
Omitted, with reason: the uniqueness of the minimisers and their gauge invariance (13:127, 13:129), which no
proof of M4-M6 reads; the variance remark of 13:137 is x.fvariance. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (R : ℕ), 2 ≤ R → 2 * R + 1 < ((F.side m : ℕ+) : ℕ) →
    InFdOn (F.law m hm) (internalLinks (centredCubeT R)) (gradField plaqRho) ∧
    (∃ X, IsSolutionXF (F.law m hm) plaqRho X) ∧ (∃ Y, IsSolutionXFR (F.law m hm) plaqRho R Y) ∧
    (∀ X, IsSolutionXF (F.law m hm) plaqRho X →
      0 < hsNorm (F.law m hm) X ∧ F.cgmStar m hm = ENNReal.ofReal (hsNorm (F.law m hm) X ^ 2)⁻¹) ∧
    (∀ Y, IsSolutionXFR (F.law m hm) plaqRho R Y →
      0 < hsNorm (F.law m hm) Y ∧ F.cgmDir m hm R = ENNReal.ofReal (hsNorm (F.law m hm) Y ^ 2)⁻¹) ∧
    F.cgmStar m hm ≤ F.cgmDir m hm R ∧
    (∀ u v : ℝ, 2 * F.Jdefect m hm R u v =
      ((F.cgmDir m hm R).toReal - (F.cgmStar m hm).toReal) * u ^ 2 +
        ((F.cgmStar m hm).toReal)⁻¹ * (v - (F.cgmStar m hm).toReal * u) ^ 2) ∧
    ∀ X Y, IsSolutionXF (F.law m hm) plaqRho X →
      IsHSProjOn (F.law m hm) (internalLinks (centredCubeT R)) X Y →
      (F.cgmDir m hm R).toReal / (F.cgmStar m hm).toReal - 1 =
          hsNorm (F.law m hm) (X - Y) ^ 2 / hsNorm (F.law m hm) Y ^ 2 ∧
      ENNReal.ofReal (hsNorm (F.law m hm) (F.βs m • (X - Y)) ^ 2) =
        cubeResidual (F.law m hm) (internalLinks (centredCubeT R))
          (fun U => F.βs m * (plaqRho U - ∫ V, plaqRho V ∂(F.law m hm)))

end CubeProblem

/-! ## x.gaussianenergy -/

namespace GaussianEnergy

/-- **x.gaussianenergy** (13:303-312), for every level `m` and every realisation `A` of the centred Gaussian
field on `ℤ⁴` with covariance `C_m` on each component (13:150; M1 `IsCentredGaussianField`). Clause map:
* "Let $A$ be the centred Gaussian field on~$\Z^4$ … whose components in this basis are independent with
  covariance~$C_m$" (13:150) → a realisation exists for every `m` (as M2 `OneStep.PartAvg`, so that the
  statements for every realisation, here and in l.movingmoments and l.quadapprox, are not empty);
* "Let $\mathfrak q$ be a real symmetric matrix with absolutely summable entries … The series converges
  in~$L^2$" → for absolutely summable `𝔮`: the double sum of `𝔮°(A)` (`centredQuad`) converges absolutely
  almost surely, and `𝔮°(A) ∈ L²`;
* "the covariance of $\mathfrak q^\circ$ and $\mathfrak q'^\circ$ is $\nf12\tr(\mathfrak qC_m\mathfrak q'C_m)$"
  → for symmetric absolutely summable `𝔮, 𝔮'` which vanish on gradients (`𝔮°` has mean zero);
* "$\E_{\rm G}[(\mathfrak f^\circ)^2]=\sigma_m^2$", `𝔣 = D²F(1)` the `flatHess` of the plaquette at the
  origin in the plane of `e_1, e_2` (M1 `plaqJ 0`), `σ_m` being `K.sigma`;
* (e.gaussianenergy) "For every finite real symmetric matrix~$\mathfrak q$ which vanishes on gradients" →
  `𝔮` symmetric, vanishing on gradients, supported in a box (`SupportedIn`), `𝒦𝔮` by `calK`,
  `‖𝔮‖_HS` by `hsNorm`, `⟨𝔣A, 𝔮A⟩` and `⟨𝔮A, K_m𝔮A⟩` by `lmatApply`, `vecInner`, `scalarCov`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  (∀ m : ℕ, ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (A : Ω₀ → Field ℤ (Lie N)),
    IsProbabilityMeasure P ∧ IsCentredGaussianField P A (scalarCov (Cm K.params m))) ∧
  ∀ (m : ℕ) (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (A : Ω₀ → Field ℤ (Lie N)),
    IsProbabilityMeasure P → IsCentredGaussianField P A (scalarCov (Cm K.params m)) →
    (∀ q : LMat N, q.AbsSummable →
      (∀ᵐ υ ∂P, Summable fun xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) =>
        |coordOf (A υ) xy.1 * q xy.1 xy.2 * coordOf (A υ) xy.2|) ∧
      MemLp (fun υ => centredQuad q (Cm K.params m) (A υ)) 2 P) ∧
    (∀ q q' : LMat N, q.AbsSummable → q.IsSymm → q.VanishesOnGrad →
      q'.AbsSummable → q'.IsSymm → q'.VanishesOnGrad →
      ∫ υ, centredQuad q (Cm K.params m) (A υ) * centredQuad q' (Cm K.params m) (A υ) ∂P =
        (1 / 2) * ∑' xyzw : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) ×
            ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)),
          q xyzw.1.1 xyzw.1.2 * scalarCov (Cm K.params m) xyzw.1.2 xyzw.2.1 *
            q' xyzw.2.1 xyzw.2.2 * scalarCov (Cm K.params m) xyzw.2.2 xyzw.1.1) ∧
    ∫ υ, centredQuad (flatHess (plaqJ 0)) (Cm K.params m) (A υ) ^ 2 ∂P = K.sigma m ^ 2 ∧
    ∀ q : LMat N, q.IsSymm → q.VanishesOnGrad → (∃ R : ℕ, q.SupportedIn R) →
      ∫ υ, (centredQuad (flatHess (plaqJ 0)) (Cm K.params m) (A υ) -
          centredQuad (calK (Kseq K.params m) q) (Cm K.params m) (A υ)) ^ 2 ∂P =
        K.sigma m ^ 2 - 2 * ∫ υ, vecInner (lmatApply (flatHess (plaqJ 0)) (A υ)) (lmatApply q (A υ)) ∂P +
          (q.hsNorm.toReal) ^ 2 +
          ∫ υ, ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
            lmatApply q (A υ) xy.1 * scalarCov (Kseq K.params m) xy.1 xy.2 * lmatApply q (A υ) xy.2 ∂P

end GaussianEnergy

/-! ## l.quadapprox -/

namespace QuadApprox

/-- **Lemma 13.4 (l.quadapprox)** (13:314-321), a quadratic approximation. Clause map:
* "For every integer $R\ge2$ there is a real symmetric matrix~$\mathfrak m_R$, indexed by pairs of internal links
  of~$Y_R$ and elements of the basis" → `∃ C` (13:6, depending on `N`), then `∀ m R`, `∃ 𝔪_R` symmetric and
  supported in the internal links of `Y_R` (`SupportedIn`, M1 `InBox`);
* "which commutes with constant conjugation and satisfies $\|\mathfrak m_R\|_{\rm HS}\le CR^2$" →
  `ConjInv`, `hsNorm`;
* "such that $\mathfrak q\coloneqq\mathcal W_0^*\mathfrak m_R\mathcal W_0$ satisfies" (e.eight) →
  `W0conj`; `𝒦𝔮` (`calK`) has absolutely summable entries (so that `(𝒦𝔮)°` is the paper's function,
  `centredQuad`), and for every realisation of the Gaussian field the difference is in `L²` and
  `E_G[(𝔣° - (𝒦𝔮)°)²] ≤ CR^{-8}`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ C : ℝ, ∀ (m R : ℕ), 2 ≤ R → ∃ mR : LMat N,
    mR.IsSymm ∧ mR.SupportedIn R ∧ mR.ConjInv ∧ mR.hsNorm ≤ ENNReal.ofReal (C * (R : ℝ) ^ 2) ∧
    (calK (Kseq K.params m) (W0conj mR)).AbsSummable ∧
    ∀ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (A : Ω₀ → Field ℤ (Lie N)),
      IsProbabilityMeasure P → IsCentredGaussianField P A (scalarCov (Cm K.params m)) →
      MemLp (fun υ => centredQuad (flatHess (plaqJ 0)) (Cm K.params m) (A υ) -
          centredQuad (calK (Kseq K.params m) (W0conj mR)) (Cm K.params m) (A υ)) 2 P ∧
      ∫ υ, (centredQuad (flatHess (plaqJ 0)) (Cm K.params m) (A υ) -
          centredQuad (calK (Kseq K.params m) (W0conj mR)) (Cm K.params m) (A υ)) ^ 2 ∂P ≤
        C * (R : ℝ) ^ (-8 : ℤ)

end QuadApprox

/-! ## l.quadtransfer -/

namespace QuadTransfer

/-- **Lemma 13.5 (l.quadtransfer)** (13:337-344), the quadratic function on the cube, a θ-node (13:148).
Clause map:
* "There is $\varsigma\ge1$, depending only on~$N$" → `∃ ς ≥ 1` first;
* "Let $\alpha\ge C$ and let $2\le R\le\alpha^{\theta_0}$ be an integer" → for every two-loop number and constant
  `C_x` of c.exit a `C`, then every level of the setting (`ExitLevels`) with `C ≤ β_m`, and `R`;
* "There is a smooth gauge invariant function~$\Phi_R$ of the internal links of~$Y_R$" → `∃ Φ`, Core
  `DependsOn`, `IsCk ∞`, `GaugeInv`;
* (e.dualresidual) `‖∂*∂Φ_R - α(F - E_mF)‖²_{L²(μ_m)} ≤ CR^{-8} + C(1+R)^ς α^{-θ₀}` → the divergence `g` of the
  gradient (`IsDivergence`, `gradField`), `F = ρ(U(p))` (`plaqRho`). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ ς : ℝ, 1 ≤ ς ∧ ∀ θ : ℝ, K.IsTwoLoopNumber θ → ∀ Cx : ℝ, 0 < Cx → ∃ C : ℝ, 0 < C ∧ ∀ βss : ℝ,
    ExitLevels K θ Cx βss fun Fl m hm => C ≤ Fl.βs m →
      ∀ R : ℕ, 2 ≤ R → (R : ℝ) ≤ Fl.βs m ^ theta0 →
        ∃ Φ : Field (Torus (Fl.side m)) (SU N) → ℝ,
          DependsOn Φ (internalLinks (centredCubeT R)) ∧
          IsCk ∞ Φ (finLinks (internalLinks (centredCubeT R))) ∧ GaugeInv Φ ∧
          ∃ g : Field (Torus (Fl.side m)) (SU N) → ℝ, IsDivergence (Fl.law m hm) (gradField Φ) g ∧
            ∫ U, (g U - Fl.βs m * (plaqRho U - ∫ V, plaqRho V ∂(Fl.law m hm))) ^ 2 ∂(Fl.law m hm) ≤
              C * (R : ℝ) ^ (-8 : ℤ) + C * (1 + R) ^ ς * Fl.βs m ^ (-theta0)

end QuadTransfer

/-! ## l.separatedtest -/

namespace SeparatedTest

/-- **Lemma 13.6 (l.separatedtest)** (13:378-385), a test function in a disjoint cube, a θ-node (13:148).
Clause map:
* "Let $\alpha\ge C$, and let $R\ge2$ be an integer with $CR^8\le\alpha^{\theta_0}$" → `c, C` for every two-loop
  number and constant `C_x`, then every level of the setting with `C ≤ β_m`, `CR⁸ ≤ β_m^{θ₀}`;
* "There is a smooth gauge invariant function~$\tilde F$ of the links of a cube disjoint from~$Y_R$" → a cube
  `{w + x : |x_i| ≤ s}` of the torus (M1 `InCubeT`) disjoint from `Y_R` (`centredCubeT`), `F̃` a function of
  its links (M1 `linksWithin`), Core `IsCk ∞`, `GaugeInv`;
* "with $\var_m[\tilde F]\le C$" and (e.exteriorcov) `cov_m[αF, F̃] ≥ cR^{-4} - CR⁸α^{-θ₀} - Cα^{-1/2}` → the
  integrals against `μ_m`, `F = ρ(U(p))`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → ∀ Cx : ℝ, 0 < Cx → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ βss : ℝ,
    ExitLevels K θ Cx βss fun Fl m hm => C ≤ Fl.βs m →
      ∀ R : ℕ, 2 ≤ R → C * (R : ℝ) ^ 8 ≤ Fl.βs m ^ theta0 →
        ∃ (w : Pt (Torus (Fl.side m))) (s : ℕ), (∀ x, InCubeT w s x → x ∉ centredCubeT R) ∧
        ∃ Ft : Field (Torus (Fl.side m)) (SU N) → ℝ,
          DependsOn Ft (linksWithin (InCubeT w s)) ∧ IsCk ∞ Ft (finLinks (linksWithin (InCubeT w s))) ∧
          GaugeInv Ft ∧
          ∫ U, (Ft U - ∫ V, Ft V ∂(Fl.law m hm)) ^ 2 ∂(Fl.law m hm) ≤ C ∧
          c * (R : ℝ) ^ (-4 : ℤ) - C * (R : ℝ) ^ 8 * Fl.βs m ^ (-theta0) - C * Fl.βs m ^ (-(1 / 2 : ℝ)) ≤
            ∫ U, (Fl.βs m * plaqRho U - ∫ V, Fl.βs m * plaqRho V ∂(Fl.law m hm)) *
              (Ft U - ∫ V, Ft V ∂(Fl.law m hm)) ∂(Fl.law m hm)

end SeparatedTest

/-! ## Theorem E -/

namespace TheoremE

/-- **Theorem E (t.cubeenergy)** (01:194-200) in the θ-form: for every two-loop number `θ`, Theorem E at the exit
data of `θ` (`Construction.CubeEnergyAtTh`) in the modular form `M2.ModularPartTh`. Its proof (13:436-460)
chooses `β_**` depending only on `N` (13:437, 13:460, "they precede the choice of~$\delta$"): the floor of the
modular form. `RootM6.Stmt` is Theorem E as printed, composed with M3's root. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → M2.ModularPartTh K θ (K.CubeEnergyAtTh θ)

end TheoremE

end M456

end YMFlow
