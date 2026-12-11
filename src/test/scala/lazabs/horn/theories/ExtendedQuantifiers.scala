/**
 * Copyright (c) 2023-2026 Jesper Amilon, Zafer Esen, Philipp Ruemmer.
 * All rights reserved.
 *
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions are met:
 *
 * * Redistributions of source code must retain the above copyright notice, this
 *   list of conditions and the following disclaimer.
 *
 * * Redistributions in binary form must reproduce the above copyright notice,
 *   this list of conditions and the following disclaimer in the documentation
 *   and/or other materials provided with the distribution.
 *
 * * Neither the name of the authors nor the names of their
 *   contributors may be used to endorse or promote products derived from
 *   this software without specific prior written permission.
 *
 * THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
 * AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
 * IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
 * DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE
 * FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
 * DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
 * SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
 * CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
 * OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
 * OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
 */

package lazabs.horn.theories

import ap.parser._
import ap.theories.{ExtArray, TheoryRegistry}
import ap.types.MonoSortedPredicate

import lazabs.horn.bottomup._
import lazabs.horn.CHCResultMatchers
import lazabs.horn.abstractions.EmptyVerificationHints
import lazabs.horn.extendedquantifiers.{InstrumentationLoop,
                                        InstrumentationOperator}
import lazabs.horn.extendedquantifiers.instrumentationoperators.{
  BooleanInstrumentationOperator, GeneralInstrumentationOperator}
import lazabs.horn.extendedquantifiers.theories.{
  ExtendedQuantifier, ExtendedQuantifierWithPredicate}
import lazabs.prover.PrincessWrapper.{expr2Formula, expr2Term}

import org.scalatest.freespec.AnyFreeSpec

class ExtendedQuantifierTests
    extends AnyFreeSpec
    with CHCResultMatchers {

  import HornClauses._
  import IExpression._

  ap.util.Debug enableAllAssertions true
  lazabs.GlobalParameters.get.assertions = true

  def solve(clauses : Seq[Clause], instOps : InstrumentationOperator*) =
    hideOutput {
      new InstrumentationLoop(clauses, EmptyVerificationHints,
                              instOps.map(op => op.exq -> op).toMap).result
    }

  val ar = ExtArray(List(Sort.Integer), Sort.Integer)
  import ar.{select, store, sort => IntArray}

  type RangeFormula = (ITerm, ITerm, ITerm) => IFormula

  // a forall that is true over the ghost range is true over every sub-range,
  // a false one over every super-range
  val forallLo : RangeFormula =
    (gLo, lo, res) => ite(expr2Formula(res), gLo <= lo, gLo >= lo)
  val forallHi : RangeFormula =
    (gHi, hi, res) => ite(expr2Formula(res), gHi >= hi, gHi <= hi)

  // an exists that is true over the ghost range is true over every
  // super-range, a false one over every sub-range
  val existsLo : RangeFormula =
    (gLo, lo, res) => ite(expr2Formula(res), gLo >= lo, gLo <= lo)
  val existsHi : RangeFormula =
    (gHi, hi, res) => ite(expr2Formula(res), gHi <= hi, gHi >= hi)

  /**
   * An extended quantifier over `ar` that aggregates the values of `pred`.
   * @param pred The predicate `p(o, i)` on the object `o` at index `i`.
   */
  def withPredicate(name           : String,
                    identity       : ITerm,
                    reduceOp       : (ITerm, ITerm) => ITerm,
                    rangeLo        : Option[RangeFormula],
                    rangeHi        : Option[RangeFormula],
                    pred           : (ITerm, ITerm) => IFormula,
                    alienConstants : Seq[ConstantTerm] = Seq())
                  : ExtendedQuantifierWithPredicate = {
    val exq = new ExtendedQuantifierWithPredicate(
      name           = name,
      arrayTheory    = ar,
      identity       = identity,
      reduceOp       = reduceOp,
      invReduceOp    = None,
      rangeFormulaLo = rangeLo,
      rangeFormulaHi = rangeHi,
      predicate      = (o, i) => expr2Term(pred(o, i)),
      alienConstants = alienConstants)
    TheoryRegistry register exq
    exq
  }

  def forallExq(pred           : (ITerm, ITerm) => IFormula,
                alienConstants : Seq[ConstantTerm] = Seq()) =
    withPredicate("\\forall", expr2Term(IBoolLit(true)),
                  (x, y) => expr2Term(expr2Formula(x) &&& expr2Formula(y)),
                  Some(forallLo), Some(forallHi), pred, alienConstants)

  def existsExq(pred : (ITerm, ITerm) => IFormula) =
    withPredicate("\\exists", expr2Term(IBoolLit(false)),
                  (x, y) => expr2Term(expr2Formula(x) ||| expr2Formula(y)),
                  Some(existsLo), Some(existsHi), pred)

  // a count is valid only for the exact range
  def numofExq(pred : (ITerm, ITerm) => IFormula) =
    withPredicate("\\numof", IIntLit(0),
                  (x, y) => ite(expr2Formula(y), x +++ 1, x),
                  None, None, pred)

  def forallOp(exq : ExtendedQuantifierWithPredicate) =
    new BooleanInstrumentationOperator(exq, Some(r => expr2Formula(r)))

  def existsOp(exq : ExtendedQuantifierWithPredicate) =
    new BooleanInstrumentationOperator(exq, Some(r => !expr2Formula(r)))

  "Sum over a range read in a loop" - {
    val sumExq = new ExtendedQuantifier(
      "sum", ar, IIntLit(0), _ + _, Some(_ - _), None, None)
    TheoryRegistry register sumExq
    val op = new GeneralInstrumentationOperator(sumExq)

    val a1 = IntArray.newConstant("a1")
    val a2 = IntArray.newConstant("a2")
    val i  = new ConstantTerm("i")
    val p  = for (k <- 0 until 2)
             yield MonoSortedPredicate("p" + k,
                                       List(IntArray, IntArray, Sort.Integer))

    def clauses(assertion : IFormula) = List(
      p(0)(a1, a2, i)     :- (i === 0),
      p(0)(a1, a2, i + 1) :- (p(0)(a1, a2, i), 3 === select(a1, i),
                                               4 === select(a2, i), i < 10),
      p(1)(a1, a2, i)     :- (p(0)(a1, a2, i), i >= 10),
      false               :- (p(1)(a1, a2, i), ~assertion)
    )

    val sum = sumExq.morphism(a1, 0, 10) // [0, 10)

    "holds" in {
      solve(clauses(sum === 30), op) should beSat
    }
    "negation fails" in {
      solve(clauses(sum =/= 30), op) should beUnsat
    }
  }

  "Forall over a range read in a loop" - {
    val a1 = IntArray.newConstant("a1")
    val i  = new ConstantTerm("i")
    val p  = for (k <- 0 until 2)
             yield MonoSortedPredicate("p" + k, List(IntArray, Sort.Integer))
    val exq = forallExq((o, j) => o === j)

    def clauses(assertion : IFormula) = List(
      p(0)(a1, i)     :- (i === 0),
      p(0)(a1, i + 1) :- (p(0)(a1, i), i === select(a1, i), i < 3),
      p(1)(a1, i)     :- (p(0)(a1, i), i >= 3),
      false           :- (p(1)(a1, i), ~assertion)
    )
    val holds = expr2Formula(exq.morphism(a1, 0, 3)) // [0, 3)

    "holds" in {
      solve(clauses(holds), forallOp(exq)) should beSat
    }
    "negation fails" in {
      solve(clauses(!holds), forallOp(exq)) should beUnsat
    }
  }

  "Exists over a range read in a loop" - {
    val a1 = IntArray.newConstant("a1")
    val i  = new ConstantTerm("i")
    val p  = for (k <- 0 until 2)
             yield MonoSortedPredicate("p" + k, List(IntArray, Sort.Integer))

    def clauses(exq : ExtendedQuantifierWithPredicate) = List(
      p(0)(a1, i)     :- (i === 0),
      p(0)(a1, i + 1) :- (p(0)(a1, i), i === select(a1, i), i < 3),
      p(1)(a1, i)     :- (p(0)(a1, i), i >= 3),
      false           :- (p(1)(a1, i), !expr2Formula(exq.morphism(a1, 0, 3)))
    )

    "with a value in the range" in {
      val exq = existsExq((o, _) => o === 2)
      solve(clauses(exq), existsOp(exq)) should beSat
    }
    "with a value outside the range" in {
      val exq = existsExq((o, _) => o === 4)
      solve(clauses(exq), existsOp(exq)) should beUnsat
    }
  }

  "Numof over a range read in a loop" - {
    val a1 = IntArray.newConstant("a1")
    val i  = new ConstantTerm("i")
    val p  = for (k <- 0 until 2)
             yield MonoSortedPredicate("p" + k, List(IntArray, Sort.Integer))

    def clauses(exq : ExtendedQuantifierWithPredicate) = List(
      p(0)(a1, i)     :- (i === 0),
      p(0)(a1, i + 1) :- (p(0)(a1, i), i === select(a1, i), i < 3),
      p(1)(a1, i)     :- (p(0)(a1, i), i >= 3),
      false           :- (p(1)(a1, i), exq.morphism(a1, 0, 3) =/= 2)
    )

    "with the right count" in {
      val exq = numofExq((o, _) => o > 0)
      solve(clauses(exq), new BooleanInstrumentationOperator(exq, None)) should
        beSat
    }
    "with a wrong count" in {
      val exq = numofExq((o, _) => o > 1)
      solve(clauses(exq), new BooleanInstrumentationOperator(exq, None)) should
        beUnsat
    }
  }

  "Forall with an alien term" - {
    val a1 = IntArray.newConstant("a1")
    val i  = new ConstantTerm("i")
    val c  = new ConstantTerm("c")
    val c0 = new ConstantTerm("c")
    val c1 = new ConstantTerm("c")
    val c2 = new ConstantTerm("c")

    "equal to the stored values" in {
      val p = for (k <- 0 until 2)
              yield MonoSortedPredicate(
                "p" + k, List(IntArray, Sort.Integer, Sort.Integer))
      val exq = forallExq((o, _) => o === c, Seq(c))
      val clauses = List(
        p(0)(a1, i, c2)     :- (i === 0, c2 === 42),
        p(0)(a1, i + 1, c0) :- (p(0)(a1, i, c0), c0 === select(a1, i),
                                i < 3),
        p(1)(a1, i, c1)     :- (p(0)(a1, i, c1), i >= 3),
        false               :- (p(1)(a1, i, c),
                                !expr2Formula(exq.morphism(a1, 0, 3, c)))
      )
      /**
       * The result here is expected to be safe, if unsafe, that means alien
       * terms are not handled properly.
       * Multiple `c` terms with the same name is introduced, to reflect that
       * in the clauses these c's are not guaranteed to be the same term.
       */
      solve(clauses, forallOp(exq)) should beSat
    }

    "different from the stored values" in {
      val d = new ConstantTerm("c")
      val p = for (k <- 0 until 2)
              yield MonoSortedPredicate(
                "p" + k, List(IntArray, Sort.Integer, Sort.Integer,
                              Sort.Integer))
      val exq = forallExq((o, _) => o === d, Seq(d))
      val clauses = List(
        p(0)(a1, i, c, d)      :- (i === 0, c === 42, d === 3),
        p(0)(a1, i + 1, c0, d) :- (p(0)(a1, i, c0, d), c0 === select(a1, i),
                                   i < 3),
        p(1)(a1, i, c1, d)     :- (p(0)(a1, i, c1, d), i >= 3),
        false                  :- (p(1)(a1, i, c2, d),
                                   !expr2Formula(exq.morphism(a1, 0, 3, d)))
      )
      /**
       * The result here is expected to be unsafe, if safe, that means an
       * assertion making sure that the guessed alien term was not added while
       * rewriting aggregate. It might also be safe if the heuristic for
       * guessing the alien term is changed (i.e., not picking the first one
       * with a matching name).
       */
      solve(clauses, forallOp(exq)) should beUnsat
    }
  }

  "Forall over a range read twice per iteration" - {
    val a1 = IntArray.newConstant("a1")
    val i  = new ConstantTerm("i")
    val p  = for (k <- 0 until 3)
             yield MonoSortedPredicate("p" + k, List(IntArray, Sort.Integer))
    val exq = forallExq((o, j) => o === j)

    def clauses(assertion : IFormula) = List(
      p(0)(a1, i)     :- (i === 0),
      p(1)(a1, i + 1) :- (p(0)(a1, i), i === select(a1, i), i < 3),
      p(0)(a1, i)     :- (p(1)(a1, i), i === select(a1, i)),
      p(2)(a1, i)     :- (p(0)(a1, i), i >= 3),
      false           :- (p(2)(a1, i), ~assertion)
    )
    val holds = expr2Formula(exq.morphism(a1, 0, 3)) // [0, 3)

    "holds" in {
      solve(clauses(holds), forallOp(exq)) should beSat
    }
    "negation fails" in {
      solve(clauses(!holds), forallOp(exq)) should beUnsat
    }
  }

  "Forall over a range written twice at the same index" - {
    val a1 = IntArray.newConstant("a1")
    val a2 = IntArray.newConstant("a2")
    val i  = new ConstantTerm("i")
    val p  = for (k <- 0 until 3)
             yield MonoSortedPredicate("p" + k, List(IntArray, Sort.Integer))
    val exq = forallExq((o, j) => o === j)

    def clauses(assertion : IFormula) = List(
      p(0)(a1, i)     :- (i === 0),
      p(1)(a2, i + 1) :- (p(0)(a1, i), a2 === store(a1, i, i), i < 3),
      p(0)(a2, i)     :- (p(1)(a1, i), a2 === store(a1, i, i)),
      p(2)(a1, i)     :- (p(0)(a1, i), i >= 3),
      false           :- (p(2)(a1, i), ~assertion)
    )
    val holds = expr2Formula(exq.morphism(a1, 0, 3)) // [0, 3)

    "holds" in {
      solve(clauses(holds), forallOp(exq)) should beSat
    }
    "negation fails" in {
      solve(clauses(!holds), forallOp(exq)) should beUnsat
    }
  }

  "Forall over a range written at two indexes per iteration" - {
    val a1 = IntArray.newConstant("a1")
    val a2 = IntArray.newConstant("a2")
    val i  = new ConstantTerm("i")
    val p  = for (k <- 0 until 3)
             yield MonoSortedPredicate("p" + k, List(IntArray, Sort.Integer))
    val exq = forallExq((o, j) => o === j)

    def clauses(assertion : IFormula) = List(
      p(0)(a1, i)     :- (i === 0),
      p(1)(a2, i)     :- (p(0)(a1, i), a2 === store(a1, i, i), i < 3),
      p(0)(a2, i + 1) :- (p(1)(a1, i), a2 === store(a1, i + 1, i + 1)),
      p(2)(a1, i)     :- (p(0)(a1, i), i >= 3),
      false           :- (p(2)(a1, i), ~assertion)
    )
    val holds = expr2Formula(exq.morphism(a1, 0, 3)) // [0, 3)

    "holds" in {
      solve(clauses(holds), forallOp(exq)) should beSat
    }
    "negation fails" in {
      solve(clauses(!holds), forallOp(exq)) should beUnsat
    }
  }

  "Two foralls in one assertion" - {
    val a1 = IntArray.newConstant("a1")
    val i  = new ConstantTerm("i")
    val p  = for (k <- 0 until 2)
             yield MonoSortedPredicate("p" + k, List(IntArray, Sort.Integer))
    val exq = forallExq((o, j) => o === j)

    def clauses(assertion : IFormula) = List(
      p(0)(a1, i)     :- (i === 0),
      p(0)(a1, i + 1) :- (p(0)(a1, i), i === select(a1, i), i < 3),
      p(1)(a1, i)     :- (p(0)(a1, i), i >= 3),
      false           :- (p(1)(a1, i), ~assertion)
    )
    val holds = expr2Formula(exq.morphism(a1, 0, 3)) &&&
                expr2Formula(exq.morphism(a1, 0, 2))

    "holds" in {
      solve(clauses(holds), forallOp(exq)) should beSat
    }
    "negation fails" in {
      solve(clauses(!holds), forallOp(exq)) should beUnsat
    }
  }

  "Foralls with different numbers of ghost variables" - {
    val a1 = IntArray.newConstant("a1")
    val a2 = IntArray.newConstant("a2")
    val i  = new ConstantTerm("i")
    val c  = new ConstantTerm("c")
    val p  = for (k <- 0 until 2)
             yield MonoSortedPredicate(
               "p" + k, List(IntArray, IntArray, Sort.Integer, Sort.Integer))
    val exqIndex = forallExq((o, j) => o === j)
    val exqAlien = forallExq((o, _) => o === c, Seq(c))

    def clauses(assertion : IFormula) = List(
      p(0)(a1, a2, i, c)     :- (i === 0, c === 42),
      p(0)(a1, a2, i + 1, c) :- (p(0)(a1, a2, i, c), i === select(a1, i),
                                 c === select(a2, i), i < 3),
      p(1)(a1, a2, i, c)     :- (p(0)(a1, a2, i, c), i >= 3),
      false                  :- (p(1)(a1, a2, i, c), ~assertion)
    )
    val holds = expr2Formula(exqIndex.morphism(a1, 0, 3)) &&&
                expr2Formula(exqAlien.morphism(a2, 0, 3, c))

    "holds" in {
      solve(clauses(holds), forallOp(exqIndex), forallOp(exqAlien)) should
        beSat
    }
    "negation fails" in {
      solve(clauses(!holds), forallOp(exqIndex), forallOp(exqAlien)) should
        beUnsat
    }
  }
}
