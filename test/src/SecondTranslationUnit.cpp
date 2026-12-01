// A second translation unit that includes IntervalNumber.hpp.
//
// The header defines functions outside the class (the operators with a scalar on the left, abs,
// join, meet and pow). They are inline, so that a program may include the header in more than
// one translation unit: without `inline`, this file and main.cpp would each define them, and the
// program would not link. The function below uses all nine; the test
// `HeaderOnly_IsUsableFromTwoTranslationUnits` in main.cpp calls it.

#include "IntervalNumber.hpp"

IntervalNumber evaluatedInSecondTranslationUnit(const IntervalNumber& a, const IntervalNumber& b)
{
    return join(abs(2.0 * a + 1.0 / b), meet(pow(a, 2.0), pow(a, IntervalNumber(2.0)))) - (1.0 - b) +
           (1.0 + a);
}
